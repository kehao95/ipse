#include "live/store.hpp"

#include <sqlite3.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <system_error>

#include <fcntl.h>
#include <sys/file.h>
#include <unistd.h>

namespace ipse::live {
namespace {

constexpr int application_id = 0x49505345; // IPSE
constexpr int schema_version = 1;
constexpr char format[] = "ipse-live-1";

struct Table {
    const char* name;
    const char* sql;
};

// Optional extension. Opening an older workspace never migrates it.
constexpr char pass_schema[] = "CREATE TABLE store_passes (name TEXT PRIMARY KEY NOT NULL)";

constexpr Table schema[] = {
    {"store_meta",
     "CREATE TABLE store_meta (singleton INTEGER PRIMARY KEY CHECK(singleton=1), "
     "format TEXT NOT NULL, urgent_next INTEGER NOT NULL CHECK(urgent_next IN (0,1)))"},
    {"jobs",
     "CREATE TABLE jobs (id INTEGER PRIMARY KEY, unique_key TEXT NOT NULL UNIQUE, "
     "kind TEXT NOT NULL, payload TEXT NOT NULL, urgent INTEGER NOT NULL CHECK(urgent IN (0,1)), "
     "state TEXT NOT NULL DEFAULT 'ready' CHECK(state IN ('ready','running','done')), "
     "current_attempt INTEGER REFERENCES attempts(id), "
     "CHECK((state='ready')=(current_attempt IS NULL)))"},
    {"attempts",
     "CREATE TABLE attempts (id INTEGER PRIMARY KEY, job_id INTEGER NOT NULL REFERENCES jobs(id), "
     "state TEXT NOT NULL CHECK(state IN ('running','complete','interrupted')), "
     "cost INTEGER NOT NULL CHECK(cost=1))"},
    {"lean_mailbox",
     "CREATE TABLE lean_mailbox (id INTEGER PRIMARY KEY, source TEXT NOT NULL, payload TEXT NOT NULL)"},
    {"lean_checkpoints",
     "CREATE TABLE lean_checkpoints (id INTEGER PRIMARY KEY, source TEXT NOT NULL, payload TEXT NOT NULL)"},
};

using Connection = std::unique_ptr<sqlite3, decltype(&sqlite3_close)>;
using Statement = std::unique_ptr<sqlite3_stmt, decltype(&sqlite3_finalize)>;

[[noreturn]] void sql_error(sqlite3* db, const char* operation) {
    throw std::runtime_error(std::string(operation) + ": " + sqlite3_errmsg(db));
}

[[noreturn]] void file_error(const std::string& operation) {
    throw std::system_error(errno, std::generic_category(), operation);
}

Connection connect(const std::string& path) {
    sqlite3* db = nullptr;
    const int rc = sqlite3_open_v2(path.c_str(), &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_FULLMUTEX,
                                   nullptr);
    Connection connection(db, sqlite3_close);
    if (rc != SQLITE_OK) {
        if (db) sql_error(db, "open workspace");
        throw std::runtime_error("cannot allocate workspace connection");
    }
    if (sqlite3_busy_timeout(db, 5000) != SQLITE_OK) sql_error(db, "set busy timeout");
    return connection;
}

class TemporaryFile {
public:
    explicit TemporaryFile(const std::string& target, bool sqlite = false)
        : filename_(target + ".tmp.XXXXXX"), sqlite_(sqlite) {
        const int fd = mkstemp(filename_.data());
        if (fd < 0) file_error("create temporary file");
        close(fd);
    }

    ~TemporaryFile() {
        if (sqlite_) {
            unlink((filename_ + "-journal").c_str());
            unlink((filename_ + "-wal").c_str());
            unlink((filename_ + "-shm").c_str());
        }
        unlink(filename_.c_str());
    }
    const std::string& path() const { return filename_; }

    bool publish(const std::string& target) const {
        auto parent = std::filesystem::path(target).parent_path();
        if (parent.empty()) parent = ".";
        const int directory = open(parent.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        if (directory < 0) file_error("open output directory");
        const int linked = link(filename_.c_str(), target.c_str());
        if (linked == 0) unlink(filename_.c_str());
        const int synced = linked == 0 ? fsync(directory) : -1;
        const int reason = errno;
        close(directory);
        errno = reason;
        if (linked == 0 && synced == 0) return true;
        if (linked != 0 && errno == EEXIST) return false;
        file_error(linked == 0 ? "sync output directory" : "publish new file");
    }

private:
    std::string filename_;
    bool sqlite_;
};

Statement prepare(sqlite3* db, const std::string& sql, const std::vector<std::string>& args) {
    sqlite3_stmt* raw = nullptr;
    const char* tail = nullptr;
    const int rc = sqlite3_prepare_v2(db, sql.c_str(), -1, &raw, &tail);
    Statement statement(raw, sqlite3_finalize);
    if (rc != SQLITE_OK) sql_error(db, "prepare SQL");
    if (!statement || std::string_view(tail).find_first_not_of(" \t\r\n") != std::string_view::npos) {
        throw std::invalid_argument("expected one SQL statement");
    }
    if (static_cast<std::size_t>(sqlite3_bind_parameter_count(statement.get())) != args.size()) {
        throw std::invalid_argument("SQL parameter count mismatch");
    }
    for (std::size_t i = 0; i < args.size(); ++i) {
        const auto& arg = args[i];
        if (sqlite3_bind_text64(statement.get(), static_cast<int>(i + 1), arg.data(),
                               arg.size(), SQLITE_TRANSIENT, SQLITE_UTF8) != SQLITE_OK) {
            sql_error(db, "bind SQL parameter");
        }
    }
    return statement;
}

void execute(sqlite3* db, const std::string& sql) {
    if (sqlite3_exec(db, sql.c_str(), nullptr, nullptr, nullptr) != SQLITE_OK) sql_error(db, "execute SQL");
}

void initialize(const std::string& target) {
    TemporaryFile temp(target, true);
    {
        auto db = connect(temp.path());
        execute(db.get(), "PRAGMA synchronous=FULL; BEGIN IMMEDIATE");
        for (const auto& table : schema) execute(db.get(), table.sql);
        execute(db.get(),
                "CREATE INDEX ready_jobs ON jobs(state,id);"
                "CREATE INDEX urgent_jobs ON jobs(state,urgent DESC,id);"
                "CREATE UNIQUE INDEX running_attempt ON attempts(job_id) WHERE state='running';"
                "CREATE INDEX checkpoints_by_source ON lean_checkpoints(source,id)");
        execute(db.get(), "INSERT INTO store_meta VALUES (1,'" + std::string(format) + "',1)");
        execute(db.get(), "PRAGMA application_id=" + std::to_string(application_id));
        execute(db.get(), "PRAGMA user_version=" + std::to_string(schema_version));
        execute(db.get(), "COMMIT; PRAGMA journal_mode=WAL");
    }
    temp.publish(target);
}

void verify_header(sqlite3* db) {
    sqlite3_file* main = nullptr;
    std::array<unsigned char, 100> header{};
    if (sqlite3_file_control(db, "main", SQLITE_FCNTL_FILE_POINTER, &main) != SQLITE_OK ||
        !main || !main->pMethods ||
        main->pMethods->xRead(main, header.data(), static_cast<int>(header.size()), 0) != SQLITE_OK) {
        throw std::runtime_error("cannot read workspace database header");
    }
    const auto header_number = [&](std::size_t offset) {
        unsigned int number = 0;
        for (std::size_t i = 0; i < 4; ++i) number = (number << 8) | header[offset + i];
        return number;
    };
    if (std::string_view(reinterpret_cast<const char*>(header.data()), 16) !=
            std::string_view("SQLite format 3", 16) ||
        header_number(68) != application_id || header_number(60) != schema_version) {
        throw std::runtime_error("unrecognized workspace database header");
    }
}

bool single_line(const std::string& value) {
    return !value.empty() && value.find_first_of("\r\n") == std::string::npos &&
           value.find('\0') == std::string::npos;
}

bool mailbox_field(const std::string& value) {
    return single_line(value) && value.find('\t') == std::string::npos;
}

} // namespace

void write_new_file(const std::string& path, const std::string& bytes) {
    if (path.empty() || path.find('\0') != std::string::npos) {
        throw std::invalid_argument("invalid output path");
    }
    TemporaryFile temp(path);
    const int fd = open(temp.path().c_str(), O_WRONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) file_error("open temporary output");
    try {
        std::size_t offset = 0;
        while (offset < bytes.size()) {
            constexpr std::size_t chunk = 1024 * 1024;
            const auto n = write(fd, bytes.data() + offset, std::min(chunk, bytes.size() - offset));
            if (n < 0 && errno == EINTR) continue;
            if (n < 0) file_error("write temporary output");
            if (n == 0) throw std::runtime_error("incomplete write to temporary output");
            offset += static_cast<std::size_t>(n);
        }
        if (fsync(fd) != 0) file_error("sync temporary output");
    } catch (...) {
        close(fd);
        throw;
    }
    if (close(fd) != 0) file_error("close temporary output");
    if (!temp.publish(path)) throw std::runtime_error("output already exists");
}

Store::Store(const std::string& path, bool create) {
    if (path.empty() || path.find('\0') != std::string::npos) {
        throw std::invalid_argument("invalid workspace path");
    }
    if (create && !std::filesystem::exists(std::filesystem::symlink_status(path))) initialize(path);
    path_ = std::filesystem::canonical(path).string();
    // WAL and the run lease use pathname-based sidecars. A hard link in a
    // different directory could otherwise open independent sidecars.
    if (std::filesystem::hard_link_count(path_) != 1) {
        // Publishing a newly created database briefly uses a second link.
        sqlite3_sleep(5);
        if (std::filesystem::hard_link_count(path_) != 1) {
            throw std::runtime_error("workspace database must have a single hard link");
        }
    }
    auto connection = connect(path_);
    db_ = connection.get();
    verify_header(db_);
    if (rows("PRAGMA application_id") != std::vector<std::vector<std::string>>{{std::to_string(application_id)}} ||
        rows("PRAGMA user_version") != std::vector<std::vector<std::string>>{{std::to_string(schema_version)}}) {
        throw std::runtime_error("unrecognized workspace database format");
    }
    for (const auto& table : schema) {
        if (rows("SELECT sql FROM sqlite_master WHERE type='table' AND name=?", {table.name}) !=
            std::vector<std::vector<std::string>>{{table.sql}}) {
            throw std::runtime_error("workspace schema mismatch: " + std::string(table.name));
        }
    }
    if (rows("SELECT format FROM store_meta WHERE singleton=1") !=
        std::vector<std::vector<std::string>>{{format}} ||
        rows("PRAGMA integrity_check(1)") != std::vector<std::vector<std::string>>{{"ok"}} ||
        !rows("PRAGMA foreign_key_check").empty()) {
        throw std::runtime_error("workspace format declaration or integrity check failed");
    }
    if (rows("PRAGMA journal_mode=WAL") != std::vector<std::vector<std::string>>{{"wal"}}) {
        throw std::runtime_error("workspace requires SQLite WAL");
    }
    exec("PRAGMA synchronous=FULL; PRAGMA foreign_keys=ON; PRAGMA trusted_schema=OFF");
    connection.release();
}

Store::~Store() {
    sqlite3_close(db_);
    if (lease_ >= 0) close(lease_);
}

void Store::exec(std::string sql, std::vector<std::string> args) {
    std::lock_guard lock(mutex_);
    if (args.empty()) {
        execute(db_, sql);
        return;
    }
    auto statement = prepare(db_, sql, args);
    if (sqlite3_step(statement.get()) != SQLITE_DONE) sql_error(db_, "execute SQL");
}

std::vector<std::vector<std::string>> Store::rows(std::string sql, std::vector<std::string> args) {
    std::lock_guard lock(mutex_);
    auto statement = prepare(db_, sql, args);
    std::vector<std::vector<std::string>> result;
    int rc;
    while ((rc = sqlite3_step(statement.get())) == SQLITE_ROW) {
        auto& row = result.emplace_back();
        for (int i = 0; i < sqlite3_column_count(statement.get()); ++i) {
            const auto* bytes = sqlite3_column_blob(statement.get(), i);
            const auto size = sqlite3_column_bytes(statement.get(), i);
            if (size == 0) row.emplace_back();
            else if (!bytes) sql_error(db_, "read SQL column");
            else row.emplace_back(static_cast<const char*>(bytes), static_cast<std::size_t>(size));
        }
    }
    if (rc != SQLITE_DONE) sql_error(db_, "read SQL rows");
    return result;
}

long long Store::last_id() {
    std::lock_guard lock(mutex_);
    return sqlite3_last_insert_rowid(db_);
}

long long Store::bytes() const {
    constexpr auto cap = static_cast<std::uintmax_t>(std::numeric_limits<long long>::max());
    auto total = std::filesystem::file_size(path_);
    if (total >= cap) return static_cast<long long>(cap);
    for (const char* suffix : {"-wal", "-shm"}) {
        std::error_code error;
        const auto size = std::filesystem::file_size(path_ + suffix, error);
        if (error == std::errc::no_such_file_or_directory) continue;
        if (error) throw std::system_error(error, "read workspace sidecar size");
        if (size >= cap - total) return static_cast<long long>(cap);
        total += size;
    }
    return static_cast<long long>(total);
}

void Store::transaction(std::function<void()> work) {
    std::lock_guard lock(mutex_);
    exec("BEGIN IMMEDIATE");
    try {
        work();
        exec("COMMIT");
    } catch (...) {
        if (!sqlite3_get_autocommit(db_)) sqlite3_exec(db_, "ROLLBACK", nullptr, nullptr, nullptr);
        throw;
    }
}

void Store::backup(const std::string& dest) {
    std::lock_guard lock(mutex_);
    if (dest.empty() || dest.find('\0') != std::string::npos) {
        throw std::invalid_argument("invalid backup path");
    }
    if (std::filesystem::exists(std::filesystem::symlink_status(dest))) {
        throw std::runtime_error("backup destination already exists");
    }
    if (!sqlite3_get_autocommit(db_)) throw std::runtime_error("backup requires a committed source");
    TemporaryFile temp(dest, true);
    {
        auto target = connect(temp.path());
        auto* backup = sqlite3_backup_init(target.get(), "main", db_, "main");
        if (!backup) sql_error(target.get(), "begin SQLite backup");
        const auto timeout = std::chrono::steady_clock::now() + std::chrono::seconds(5);
        int rc;
        do {
            rc = sqlite3_backup_step(backup, -1);
            if (rc == SQLITE_BUSY || rc == SQLITE_LOCKED) sqlite3_sleep(10);
        } while ((rc == SQLITE_BUSY || rc == SQLITE_LOCKED) &&
                 std::chrono::steady_clock::now() < timeout);
        const int finish = sqlite3_backup_finish(backup);
        if (rc != SQLITE_DONE || finish != SQLITE_OK) sql_error(target.get(), "finish SQLite backup");
        execute(target.get(), "PRAGMA journal_mode=DELETE");
    }
    if (!temp.publish(dest)) throw std::runtime_error("backup destination already exists");
}

void Store::lean_put(const std::string& source, const std::string& payload) {
    if (!mailbox_field(source) || !mailbox_field(payload)) {
        throw std::invalid_argument("Lean mailbox fields must be nonempty single tab-separated fields");
    }
    // One SQLite statement makes a retried post idempotent, including the
    // window between publishing a lemma and saving the producer's cursor.
    exec("INSERT INTO lean_mailbox(source,payload) SELECT ?1,?2 "
         "WHERE NOT EXISTS (SELECT 1 FROM lean_mailbox WHERE source=?1 AND payload=?2)",
         {source, payload});
}

std::string Store::lean_read(long long after, const std::string& exclude) {
    if (after < 0) throw std::invalid_argument("Lean mailbox cursor cannot be negative");
    std::string result;
    for (const auto& row : rows(
             "SELECT id,source,payload FROM lean_mailbox WHERE id>? AND source<>? ORDER BY id",
             {std::to_string(after), exclude})) {
        if (!mailbox_field(row[1]) || !mailbox_field(row[2])) {
            throw std::runtime_error("invalid Lean mailbox record");
        }
        result += row[0] + '\t' + row[1] + '\t' + row[2] + '\n';
    }
    return result;
}

void Store::lean_save(const std::string& source, const std::string& payload) {
    if (!mailbox_field(source) || !single_line(payload)) {
        throw std::invalid_argument("Lean checkpoint requires nonempty single-line fields");
    }
    exec("INSERT INTO lean_checkpoints (source,payload) VALUES (?,?)", {source, payload});
}

std::string Store::lean_load(const std::string& source) {
    if (!mailbox_field(source)) throw std::invalid_argument("invalid Lean checkpoint source");
    const auto checkpoint = rows(
        "SELECT payload FROM lean_checkpoints WHERE source=? ORDER BY id DESC LIMIT 1", {source});
    if (checkpoint.empty()) return {};
    const auto& payload = checkpoint.front().front();
    if (!single_line(payload)) throw std::runtime_error("invalid Lean checkpoint record");
    return payload;
}

void Store::acquire() {
    std::lock_guard lock(mutex_);
    if (lease_ >= 0) return;
    // Keep the lock on a sidecar inode. SQLite's POSIX locks are on the database inode.
    const int fd = open((path_ + ".run-lock").c_str(), O_RDWR | O_CREAT | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0) file_error("open workspace run lease");
    if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
        const int reason = errno;
        close(fd);
        errno = reason;
        file_error("acquire workspace run lease");
    }
    try {
        transaction([&] {
            exec("UPDATE attempts SET state='interrupted' WHERE state='running';"
                 "UPDATE jobs SET state='ready',current_attempt=NULL WHERE state='running'");
        });
    } catch (...) {
        close(fd);
        throw;
    }
    lease_ = fd;
}

bool Store::pass_enabled(const std::string& pass) {
    std::lock_guard lock(mutex_);
    if (!mailbox_field(pass)) throw std::invalid_argument("invalid pass identifier");
    const auto table = rows("SELECT sql FROM sqlite_master WHERE type='table' AND name='store_passes'");
    if (table.empty()) return false;
    if (table.front().front() != pass_schema) throw std::runtime_error("workspace pass schema mismatch");
    return !rows("SELECT 1 FROM store_passes WHERE name=?", {pass}).empty();
}

void Store::enable_pass(const std::string& pass, std::function<void()> backfill) {
    std::lock_guard lock(mutex_);
    if (lease_ < 0) throw std::logic_error("enabling a pass requires the run lease");
    if (!sqlite3_get_autocommit(db_)) throw std::logic_error("enabling a pass requires its own transaction");
    transaction([&] {
        if (rows("SELECT 1 FROM sqlite_master WHERE type='table' AND name='store_passes'").empty())
            exec(pass_schema);
        if (pass_enabled(pass)) return;
        // Commit the cut and its pending work atomically. A marker only
        // means that the pass is enabled, never that a job has succeeded.
        exec("INSERT INTO store_passes(name) VALUES(?)", {pass});
        backfill();
    });
}

bool Store::enqueue(const std::string& unique_key, const std::string& kind,
                    const std::string& payload, bool urgent) {
    std::lock_guard lock(mutex_);
    exec("INSERT INTO jobs (unique_key,kind,payload,urgent) VALUES (?,?,?,?) "
         "ON CONFLICT(unique_key) DO NOTHING",
         {unique_key, kind, payload, urgent ? "1" : "0"});
    return sqlite3_changes(db_) == 1;
}

std::optional<Job> Store::take(long long budget) {
    std::lock_guard lock(mutex_);
    if (lease_ < 0) throw std::logic_error("claiming work requires the run lease");
    if (budget < 0) throw std::invalid_argument("work budget cannot be negative");
    std::optional<Job> job;
    transaction([&] {
        // Attempt ids increase by one and attempts are append-only.
        if (budget == 0 ||
            !rows("SELECT 1 FROM attempts WHERE id>=? LIMIT 1", {std::to_string(budget)}).empty()) return;
        const bool urgent_next = rows("SELECT urgent_next FROM store_meta")[0][0] == "1";
        const char* sql = urgent_next
            ? "SELECT id,kind,payload FROM jobs WHERE state='ready' ORDER BY urgent DESC,id LIMIT 1"
            : "SELECT id,kind,payload FROM jobs WHERE state='ready' ORDER BY id LIMIT 1";
        const auto candidates = rows(sql);
        if (candidates.empty()) return;
        const auto& candidate = candidates.front();
        exec("INSERT INTO attempts (job_id,state,cost) VALUES (?,'running',1)", {candidate[0]});
        const auto attempt = last_id();
        exec("UPDATE jobs SET state='running',current_attempt=? WHERE id=?",
             {std::to_string(attempt), candidate[0]});
        exec("UPDATE store_meta SET urgent_next=1-urgent_next WHERE singleton=1");
        job = Job{std::stoll(candidate[0]), attempt, candidate[1], candidate[2]};
    });
    return job;
}

bool Store::complete(const Job& job, std::function<void()> publish) {
    std::lock_guard lock(mutex_);
    if (lease_ < 0) throw std::logic_error("completing work requires the run lease");
    const auto id = std::to_string(job.id);
    const auto attempt = std::to_string(job.attempt);
    bool completed = false;
    transaction([&] {
        exec("UPDATE attempts SET state='complete' WHERE id=? AND job_id=? AND state='running' "
             "AND EXISTS (SELECT 1 FROM jobs WHERE id=? AND state='running' AND current_attempt=?)",
             {attempt, id, id, attempt});
        if (sqlite3_changes(db_) != 1) return;
        exec("UPDATE jobs SET state='done' WHERE id=?", {id});
        publish();
        completed = true;
    });
    return completed;
}

} // namespace ipse::live
