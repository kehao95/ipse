#pragma once
#include "store.hpp"
#include "record.hpp"
#include <cstdint>

namespace ipse::live {
struct Budget {
    long long steps = 10000, ms = 0, bytes = 0;
    unsigned workers = 1;
    bool compose = false, distill = false, directed = false, grow = false;
    std::string until;
};
void init(Store&);
std::vector<record::Bundle> source_answers(Store&, const std::string& name);
void add(Store&, const std::string& name, const std::string& file,
         const std::string& defer, bool compact);
void link(Store&, const std::string& from, const std::string& to, const std::string& policy);
void withdraw(Store&, const std::string& from, const std::string& to, const std::string& givens);
void refine(Store&, const std::string& name);
void candidate(Store&, const std::string& owner, const std::string& label,
               const std::string& file, const std::string& empty, bool search_exclusion);
int deliver_exclusion(Store&, const std::string& owner, const std::string& label,
                      const std::string& question, const std::string& proof);
int run(Store&, const Budget&);
void show(Store&, bool trace);
void oppose(Store&, const std::string& owner, const std::string& empty);
void frontier(Store&, const std::string& owner, const std::string& file);
void methods(Store&, const std::string& owner, const std::string& file, bool load);
int deliver(Store&, const std::string& name, const std::string& question,
            const std::string& path, const std::string& avoid);
}
