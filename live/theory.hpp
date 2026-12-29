#pragma once
#include "store.hpp"
#include "record.hpp"

namespace ipse::live {
// Explicit batch operation. Does not alter the questions or authorize rules.
int distill(Store&, const std::vector<std::string>& args);
int theory(Store&, const std::string& id, const std::string& directory);
void use(Store&, const std::string& id, const std::string& owner);
record::Bundle import_law(Store&, const std::string& id, const Problem&);
}
