#pragma once
#include "kernel.hpp"
#include <optional>

namespace ipse {

// Incremental entry to the same rules used by check(). Handles belong to one
// session. An empty match means a premise is unsatisfied. A resource abort
// throws Result, just as when checking a complete term inside the kernel.
class Judgments {
    struct State;
    std::unique_ptr<State> state;
public:
    using Id = std::size_t;
    struct Fact { Id id; };
    struct Scope { Id id; };
    explicit Judgments(const Problem&, Limits = {});
    ~Judgments();
    static constexpr Scope root{0};

    Fact universe(Scope);
    Fact constant(Scope, Id declaration);
    Fact variable(Scope, Id position); // counted from the outside
    bool is_domain(Fact);
    std::optional<T> argument_type(Fact);

    struct Extension { Scope scope; std::string name; };
    Extension extend(Fact domain);
    std::optional<Fact> meet(Fact function, Fact argument);
    std::optional<Fact> meet(Tag binder, Fact domain, Fact body);
    bool answers(Fact);
    T term(Fact) const;
    T type_of(Fact) const;
};
}
