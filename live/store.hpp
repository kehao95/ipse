#pragma once

#include <functional>
#include <limits>
#include <mutex>
#include <optional>
#include <string>
#include <vector>

struct sqlite3;

namespace ipse::live {

void write_new_file(const std::string& path, const std::string& bytes);

struct Job {
    long long id;
    long long attempt;
    std::string kind;
    std::string payload;
};

class Store {
public:
    explicit Store(const std::string& path, bool create = true);
    ~Store();
    Store(const Store&) = delete;
    Store& operator=(const Store&) = delete;

    void exec(std::string sql, std::vector<std::string> args = {});
    std::vector<std::vector<std::string>> rows(
        std::string sql, std::vector<std::string> args = {});
    long long last_id();
    long long bytes() const;
    void transaction(std::function<void()> work);
    void backup(const std::string& dest);

    void lean_put(const std::string& source, const std::string& payload);
    std::string lean_read(long long after, const std::string& exclude);
    void lean_save(const std::string& source, const std::string& payload);
    std::string lean_load(const std::string& source);

    // Bound the cumulative billed attempts. A retry consumes another unit.
    void acquire();
    bool enqueue(const std::string& unique_key, const std::string& kind,
                 const std::string& payload, bool urgent = false);
    std::optional<Job> take(long long budget = std::numeric_limits<long long>::max());
    bool complete(const Job& job, std::function<void()> publish);

private:
    sqlite3* db_ = nullptr;
    std::string path_;
    int lease_ = -1;
    std::recursive_mutex mutex_;
};

} // namespace ipse::live
