#pragma once
#include "record.hpp"
#include <optional>
#include <set>

namespace ipse::live {

using record::Bundle;

// The caller may reschedule interrupted work. Empty optionals are failed
// attempts under the current inputs.
struct Interrupted : record::Missing { using record::Missing::Missing; };

void validate(const Problem& q);
Problem opened(const Problem& q);
std::vector<Bundle> seeds(const Problem& q);
std::optional<T> domain(const Bundle& f);
bool function_type(const Bundle&, T);
// One depth slice for a function-valued argument. Empty means the slice
// did not produce a checked construction. Exclusions disable named seeds.
// Additional inputs must transfer to the exact receiving scope.
std::optional<Bundle> seek_argument(const Bundle& f, unsigned depth,
                                    const std::set<std::string>& exclude = {},
                                    const std::vector<Bundle>& additional = {});
std::optional<Bundle> apply(const Bundle& f, const Bundle& x);
// dst is the exact receiving scope, typically opened(original_question).
std::optional<Bundle> transfer(const Bundle& src, const Problem& dst);
std::optional<Bundle> abstract(const Bundle& src);
std::optional<Bundle> extract(const Bundle& src);
std::optional<Bundle> finish(const Bundle& item, const Problem& q);

std::string key(const T& type);
std::string key(const Problem& env, const T& type);
std::string support(const Bundle& b);

}
