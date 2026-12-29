#pragma once
#include "record.hpp"

namespace ipse::distillation {

// A derivation in the source problem, with precisely one site factored
// through the common rule. The source proof is kept for comparison.
struct Instance {
    std::size_t source, site;
    record::Bundle rebuilt;
};

struct Law {
    record::Bundle rule;
    std::vector<Instance> instances;
};

// All inputs are untrusted. A rejected input rejects the batch, an
// interrupted check is unresolved, and a missed pattern proves nothing.
std::vector<Law> discover(const std::vector<record::Bundle>& inputs);
// Replay just the recorded replacement. Return its source identity,
// independent of unused assumptions and proof-local definitions.
std::string audit(const record::Bundle& law, const record::Bundle& original,
                  std::size_t site, const record::Bundle& rebuilt);
}
