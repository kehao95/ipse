#pragma once
#include <cstddef>
#include <initializer_list>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace horos {

// Input trees distinguish bound references from names in the signature.
// Binder names are for authors and diagnostics only.
enum class Tag { var, con, type, kind, pi, lam, app };
struct Node;
struct T {
    std::shared_ptr<const Node> node;
    explicit operator bool() const { return bool(node); }
    const Node* operator->() const { return node.get(); }
    template<class... Rest> T operator()(T first, Rest... rest) const;
};
struct Node {
    Tag tag;
    std::string name;
    T left, right;
    bool shape_ok() const {
        switch (tag) {
        case Tag::type: case Tag::kind: return !left && !right && name.empty();
        case Tag::var: case Tag::con: return !left && !right;
        case Tag::app: return left && right && name.empty();
        case Tag::pi: case Tag::lam: return left && right;
        }
        return false;
    }
};
inline bool valid_name(const std::string& name) {
    return !name.empty() && name.size() <= 256 &&
        name.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-.")
            == std::string::npos;
}
inline T make(Tag k, std::string n = {}, T a = {}, T b = {}) {
    return {std::make_shared<const Node>(Node{k, std::move(n), a, b})};
}
inline T type() { return make(Tag::type); }
inline T kind() { return make(Tag::kind); }
inline T v(std::string n) { return make(Tag::var, std::move(n)); }
inline T c(std::string n) { return make(Tag::con, std::move(n)); }
inline T app(T f, T u) { return make(Tag::app, {}, f, u); }
template<class... Rest> T T::operator()(T first, Rest... rest) const {
    T result = app(*this, first);
    ((result = app(result, rest)), ...);
    return result;
}
inline T pi(std::string n, T a, T b) { return make(Tag::pi, std::move(n), a, b); }
inline T lam(std::string n, T a, T b) { return make(Tag::lam, std::move(n), a, b); }
inline T arrow(T a, T b) { return pi("", a, b); } // anonymous binder
struct Binding { std::string name; T type; };
inline T bind_all(Tag tag, std::initializer_list<Binding> bs, T body) {
    for (auto i = bs.end(); i != bs.begin();) {
        --i;
        body = make(tag, i->name, i->type, body);
    }
    return body;
}
inline T pi(std::initializer_list<Binding> bs, T b) { return bind_all(Tag::pi, bs, b); }
inline T lam(std::initializer_list<Binding> bs, T b) { return bind_all(Tag::lam, bs, b); }

struct Decl {
    std::string name;
    T type;
    T body = {};
    bool assumption = false; // caller's classification, never grants authority
};
inline Decl assume(std::string n, T a) { return {std::move(n), a, {}, true}; }
struct Problem {
    std::vector<Decl> signature;
    std::vector<Binding> context;
    T goal;
};
struct Proof { std::vector<Decl> defs; T term; };

enum class Status { accept, reject, abort };
struct Limits {
    std::size_t steps = 4'000'000;
    std::size_t nodes = 200'000;
    std::size_t depth = 256;
};
struct Result {
    Status status;
    std::string diagnostic;
    std::size_t steps = 0, nodes = 0;
    // Indices in the supplied signature followed by the checked definitions.
    std::vector<std::size_t> used, locals;
};
Result check(const Problem&, const Proof&, Limits = {});

} // namespace horos
