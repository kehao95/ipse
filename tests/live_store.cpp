#include "live/store.hpp"

#include <cassert>
#include <csignal>
#include <cstdlib>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <string>

#include <sys/wait.h>
#include <unistd.h>

using ipse::live::Store;
using ipse::live::write_new_file;

namespace {

template <typename Work>
bool fails(Work work) {
    try {
        work();
        return false;
    } catch (const std::exception&) {
        return true;
    }
}

void await_child(pid_t child, int exit_code, bool signalled = false) {
    int status = 0;
    assert(waitpid(child, &status, 0) == child);
    if (signalled) {
        assert(WIFSIGNALED(status) && WTERMSIG(status) == exit_code);
    } else {
        assert(WIFEXITED(status) && WEXITSTATUS(status) == exit_code);
    }
}

struct Sandbox {
    std::filesystem::path path;
    Sandbox() {
        char directory[] = "/tmp/ipse-store-test.XXXXXX";
        const auto* created = mkdtemp(directory);
        if (!created) throw std::runtime_error("cannot create test directory");
        path = created;
    }

    ~Sandbox() { std::filesystem::remove_all(path); }
};

} // namespace

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "publish") {
        Store connection(argv[2], false);
        if (!fails([&] { connection.acquire(); })) return 2;
        connection.lean_put("worker-b", "portable-b");
        connection.lean_save("worker-b", "[1]");
        return 0;
    }
    const Sandbox sandbox;
    const auto db = (sandbox.path / "work.ipse").string();
    const auto snapshot = (sandbox.path / "snapshot.ipse").string();
    const auto unrelated = (sandbox.path / "unrelated.ipse").string();

    const auto output = (sandbox.path / "proof.p").string();
    const std::string expected{"proof\0bytes", 11};
    write_new_file(output, expected);
    assert(fails([&] { write_new_file(output, "different proof"); }));
    std::ifstream exported(output, std::ios::binary);
    const std::string actual{std::istreambuf_iterator<char>(exported), {}};
    assert(actual == expected);

    assert(fails([&] { Store absent(db, false); }));
    std::ofstream(unrelated) << "ipse1\n";
    assert(fails([&] { Store wrong(unrelated); }));
    assert(std::filesystem::file_size(unrelated) == 7);
    const auto empty = (sandbox.path / "empty.ipse").string();
    std::ofstream{empty}.close();
    assert(fails([&] { Store wrong(empty); }));
    assert(std::filesystem::file_size(empty) == 0);

    {
        Store store(db);
        assert(store.bytes() > 0);
        const auto alias = sandbox.path / "alias.ipse";
        std::filesystem::create_hard_link(db, alias);
        assert(fails([&] { Store duplicate(alias.string(), false); }));
        std::filesystem::remove(alias);
        assert(store.rows("PRAGMA journal_mode") == decltype(store.rows("")){{"wal"}});
        assert(store.rows("PRAGMA synchronous") == decltype(store.rows("")){{"2"}});
        assert(fails([&] { store.take(); }));
        store.acquire();
        assert(store.enqueue("old", "goal", "A"));
        assert(store.enqueue("priority", "publish", "B", true));
        assert(!store.enqueue("old", "goal", "A"));
        assert(!store.take(0));
        const auto first = store.take(2);
        assert(first && first->kind == "publish" && first->payload == "B");
        const auto second = store.take(2);
        assert(second && second->kind == "goal" && second->payload == "A");
        assert(store.enqueue("later", "goal", "C"));
        assert(!store.take(2));

        assert(fails([&] {
            store.complete(*first, [&] {
                assert(store.enqueue("rollback", "goal", "D"));
                throw std::runtime_error("failed publication");
            });
        }));
        assert(store.rows("SELECT 1 FROM jobs WHERE unique_key='rollback'").empty());
        assert(store.complete(*first, [] {}));
        assert(!store.complete(*first, [] { std::abort(); }));
        assert(store.complete(*second, [] {}));

        const pid_t publisher = fork();
        assert(publisher >= 0);
        if (publisher == 0) {
            execl(argv[0], argv[0], "publish", db.c_str(), nullptr);
            _exit(3);
        }
        await_child(publisher, 0);

        store.lean_put("worker-a", "portable-a");
        store.lean_put("worker-a", "portable-a");
        assert(store.lean_read(0, "worker-a") == "1\tworker-b\tportable-b\n");
        assert(store.lean_read(1, "worker-b") == "2\tworker-a\tportable-a\n");
        assert(store.lean_load("unknown").empty());
        assert(store.lean_load("worker-b") == "[1]");
        assert(fails([&] { store.lean_save("worker-a", "two\nlines"); }));
        store.lean_save("worker-a", "[7]");
        store.lean_save("worker-a", "[\t8]");
        assert(store.lean_load("worker-a") == "[\t8]");
        assert(store.lean_read(0, "worker-a") == "1\tworker-b\tportable-b\n");
        store.backup(snapshot);
        assert(!std::filesystem::exists(snapshot + "-wal"));
        assert(fails([&] { store.backup(snapshot); }));
        Store restored(snapshot, false);
        assert(restored.lean_read(0, "") == store.lean_read(0, ""));
        assert(restored.lean_load("worker-a") == "[\t8]");
        assert(restored.lean_load("worker-b") == "[1]");
        assert(restored.rows("SELECT state FROM jobs ORDER BY id") ==
               store.rows("SELECT state FROM jobs ORDER BY id"));
    }

    const pid_t crashed = fork();
    assert(crashed >= 0);
    if (crashed == 0) {
        try {
            Store store(db, false);
            store.acquire();
            const auto job = store.take(3);
            if (!job || job->payload != "C") _exit(4);
            store.complete(*job, [&] {
                if (!store.enqueue("uncommitted", "goal", "E")) _exit(5);
                raise(SIGKILL);
            });
        } catch (const std::exception& e) {
            std::fprintf(stderr, "%s\n", e.what());
            _exit(6);
        }
        _exit(7);
    }
    await_child(crashed, SIGKILL, true);

    Store resumed(db, false);
    resumed.acquire();
    assert(resumed.rows("SELECT id FROM jobs WHERE unique_key='uncommitted'").empty());
    assert(resumed.rows("SELECT state FROM attempts WHERE id=3") ==
           decltype(resumed.rows("")){{"interrupted"}});
    assert(!resumed.take(3));
    const auto retry = resumed.take(4);
    assert(retry && retry->payload == "C" && retry->attempt == 4);
    auto stale = *retry;
    stale.attempt = 3;
    assert(!resumed.complete(stale, [] { std::abort(); }));
    assert(resumed.complete(*retry, [] {}));
    assert(!resumed.take());

    // An internal format mismatch cannot be repaired by opening the file.
    {
        Store tampered(snapshot, false);
        tampered.exec("UPDATE store_meta SET format='other'");
    }
    assert(fails([&] { Store wrong(snapshot); }));
}
