#pragma once
#include "store.hpp"
#include "explore/distill.hpp"
#include <optional>

namespace ipse::live {
// Both mutations run in the caller's transaction. Keep the source order
// passed to discover(). The returned IDs follow the order of its laws.
void prepare_theory(Store&);
std::vector<std::string> publish_laws(Store&, const std::vector<record::Bundle>& inputs,
                                      const std::vector<distillation::Law>& laws);

// Only a missing or incompatible receiving scope may skip the import.
// A corrupt rule or reconstruction still fails; interrupted checks propagate.
std::optional<record::Bundle> try_import_law(Store&, const std::string& id, const Problem&);

// Explicit batch operation. Does not alter the questions or authorize rules.
int distill(Store&, const std::vector<std::string>& args);
int theory(Store&, const std::string& id, const std::string& directory);
void use(Store&, const std::string& id, const std::string& owner);
}
