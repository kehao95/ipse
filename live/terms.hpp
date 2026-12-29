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
// Shape hint only. The result may refer to the first (unfilled) binder.
// Use key() with its wildcard fallback; never treat the body as a proof.
std::optional<T> codomain(const Bundle& f);
bool function_type(const Bundle&, T);
// One depth slice for a function-valued argument. Empty means the slice
// did not produce a checked construction. Exclusions disable named seeds.
// Additional inputs must transfer to the exact receiving scope.
// One bounded proof search for a scoped goal. A miss carries no negation.
std::optional<Bundle> seek_goal(const Problem&, unsigned depth,
                                const std::set<std::string>& exclude = {},
                                const std::vector<Bundle>& additional = {});
std::optional<Bundle> seek_argument(const Bundle& f, unsigned depth,
                                    const std::set<std::string>& exclude = {},
                                    const std::vector<Bundle>& additional = {});
// Applying a curried rule (including a declared joint constructor) binds
// all dependent uses to x. A partial application is another checked item.
std::optional<Bundle> apply(const Bundle& f, const Bundle& x);
// In a common scope, build and check λx. outer (inner x) without an x.
std::optional<Bundle> compose(const Bundle& outer, const Bundle& inner);
// Recover the first input along a checked curried route to this exact goal.
std::optional<Problem> prerequisite(const Bundle& rule, Problem target);
// dst is the exact receiving scope, typically opened(original_question).
// Try to discharge missing givens by making them explicit parameters.
std::optional<Bundle> conditional(const Bundle& src, const Problem& dst);
std::optional<Bundle> transfer(const Bundle& src, const Problem& dst);
std::optional<Bundle> abstract(const Bundle& src);
std::optional<Bundle> extract(const Bundle& src);
std::optional<Bundle> finish(const Bundle& item, const Problem& q);

std::string key(const T& type);
std::string key(const Problem& env, const T& type);
std::string support(const Bundle& b);

}
