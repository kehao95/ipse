#pragma once
#include "terms.hpp"

namespace ipse::live {
// A route is a checked function. Each argument is still a question.
struct Route {
    Bundle function;
    std::vector<Problem> inputs;
};
std::optional<Route> specialize(const Bundle&, const Problem&,
                                bool* waiting=nullptr, const Bundle* hint=nullptr);
std::optional<Route> meet(const Bundle& outer, const Bundle& inner,
                          std::size_t index, const Problem& goal);
std::optional<std::string> learn(const Bundle&);
void validate_method(const std::string&);
std::optional<Bundle> reuse_method(const Problem&, const std::string&, const std::set<std::string>&);
}
