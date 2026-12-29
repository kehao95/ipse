#include "record.hpp"
#include <algorithm>
#include <charconv>
#include <fstream>
#include <sstream>

namespace ipse::record {
namespace {
using Error = std::runtime_error;
using Decls = std::vector<Decl>;
constexpr std::size_t max_bytes = 16 * 1024 * 1024;
constexpr std::size_t max_terms = 200'000;
constexpr std::size_t max_depth = 256;

void validate(const std::string& name) {
    if (!valid_name(name)) throw Error("invalid symbol name");
}

// Prefix trees. The ith binder from the outside has slot i. Repeated
// references denote that same slot, never a fresh choice.
struct Writer {
    std::string out;
    std::vector<std::string> scope;
    std::size_t terms = 0;
    void term(const T& t, std::size_t depth = 0) {
        if (!t) throw Missing("missing input term");
        if (depth > max_depth || ++terms > max_terms) throw Missing("record limit");
        out += ' ';
        const auto& e = *t.node;
        if (!e.shape_ok()) throw Error("malformed node");
        if (!e.name.empty()) validate(e.name);
        switch (e.tag) {
        case Tag::type: out += 'T'; break;
        case Tag::kind: out += 'K'; break;
        case Tag::con: validate(e.name); out += "@" + e.name; break;
        case Tag::var: {
            auto it = std::find(scope.rbegin(), scope.rend(), e.name);
            if (it == scope.rend() || e.name.empty()) throw Error("unbound slot " + e.name);
            out += "#" + std::to_string(scope.size() - 1 - (it-scope.rbegin()));
            break;
        }
        case Tag::pi: case Tag::lam: case Tag::app:
            out += e.tag == Tag::app ? 'A' : e.tag == Tag::pi ? 'P' : 'L';
            term(e.left, depth+1);
            if (e.tag != Tag::app) scope.push_back(e.name);
            term(e.right, depth+1);
            if (e.tag != Tag::app) scope.pop_back();
            break;
        }
        if (out.size() > max_bytes) throw Missing("record byte limit");
    }
    void decl(const Decl& d) {
        validate(d.name);
        if (d.body && d.assumption) throw Error("marked assumption with body");
        out += d.body ? "def " : d.assumption ? "given " : "symbol ";
        out += d.name;
        term(d.type);
        if (d.body) term(d.body);
        out += '\n';
    }
    void question(const Problem& q) {
        for (const auto& d : q.signature) decl(d);
        for (const auto& b : q.context) {
            validate(b.name);
            out += "local"; term(b.type); out += '\n';
            scope.push_back(b.name);
        }
        out += "goal"; term(q.goal); out += '\n';
        scope.clear();
    }
    void proof(const Problem& q, const Proof& p) {
        for (const auto& d : p.defs) decl(d);
        for (const auto& b : q.context) { validate(b.name); scope.push_back(b.name); }
        out += "term"; term(p.term); out += '\n';
        scope.clear();
    }
    std::string finish() {
        if (out.size()+4 > max_bytes) throw Missing("record byte limit");
        return out + "end\n";
    }
};

std::string slot(std::size_t i) { return "_" + std::to_string(i); }

class Reader {
    std::string data;
    std::size_t pos = 0, terms = 0;
    std::string next() {
        pos = data.find_first_not_of(" \t\r\n", pos);
        if (pos == std::string::npos) throw Missing("incomplete record");
        auto start = pos;
        pos = data.find_first_of(" \t\r\n", pos);
        if (pos == std::string::npos) pos = data.size();
        if (pos-start > 257) throw Error("oversize token");
        return data.substr(start, pos-start);
    }
    T term(std::size_t scope = 0, std::size_t depth = 0) {
        if (depth > max_depth || ++terms > max_terms) throw Missing("record limit");
        const auto s = next();
        if (s == "T") return type();
        if (s == "K") return kind();
        if (s[0] == '@') { validate(s.substr(1)); return c(s.substr(1)); }
        if (s[0] == '#') {
            std::size_t i;
            auto end = s.data()+s.size();
            auto x = std::from_chars(s.data()+1, end, i);
            if (x.ec != std::errc{} || x.ptr != end || i >= scope) throw Error("invalid slot " + s);
            return v(slot(i));
        }
        if (s != "P" && s != "A" && s != "L") throw Error("invalid term tag " + s);
        auto a = term(scope, depth+1);
        if (s == "A") return app(a, term(scope, depth+1));
        return make(s=="P" ? Tag::pi : Tag::lam, slot(scope), a, term(scope+1, depth+1));
    }
public:
    explicit Reader(const std::string& bytes) {
        if (bytes.size() > max_bytes) throw Missing("record byte limit");
        data = bytes;
        expect("ipse1");
    }
    Reader(const std::string& path, const std::string& format) {
        std::ifstream in(path, std::ios::binary);
        if (!in) throw Missing("cannot open " + path);
        char buf[8192];
        do {
            in.read(buf, sizeof buf);
            data.append(buf, static_cast<std::size_t>(in.gcount()));
            if (data.size() > max_bytes) throw Missing("record byte limit");
        } while (in);
        if (in.bad()) throw Missing("cannot read " + path);
        expect("ipse1"); expect(format);
    }
    void expect(const std::string& token) {
        if (next() != token) throw Error("expected " + token);
    }
    void finish() {
        expect("end");
        if (data.find_first_not_of(" \t\r\n", pos) != std::string::npos) throw Error("trailing data");
    }
    std::string declarations(Decls& ds) {
        for (;;) {
            auto tag = next();
            if (tag != "symbol" && tag != "given" && tag != "def") return tag;
            auto name = next(); validate(name);
            auto ty = term();
            ds.push_back({name, ty, tag=="def" ? term() : T{}, tag=="given"});
        }
    }
    Problem question() {
        Problem q;
        auto tag = declarations(q.signature);
        while (tag == "local") {
            auto i = q.context.size();
            q.context.push_back({slot(i), term(i)});
            tag = next();
        }
        if (tag != "goal") throw Error("expected goal");
        q.goal = term(q.context.size());
        return q;
    }
    Proof proof(const Problem& q) {
        Proof p;
        if (declarations(p.defs) != "term") throw Error("expected term");
        p.term = term(q.context.size());
        return p;
    }
};
} // namespace

std::string encode(const Problem& q) {
    Writer w{"ipse1 question\n", {}}; w.question(q); return w.finish();
}
std::string encode(const Problem& q, const Proof& p) {
    Writer w{"ipse1 proof\n", {}}; w.proof(q,p); return w.finish();
}
std::string encode(const Bundle& b) {
    Writer w{"ipse1 bundle\n", {}}; w.question(b.problem); w.proof(b.problem,b.proof); return w.finish();
}
Problem parse_question(const std::string& text) {
    Reader r(text); r.expect("question"); auto q = r.question(); r.finish(); return q;
}
Bundle parse_bundle(const std::string& text) {
    Reader r(text); r.expect("bundle"); auto q = r.question(); auto p = r.proof(q);
    r.finish(); return {std::move(q), std::move(p)};
}
Problem question(const std::string& file) {
    Reader r(file, "question"); auto q = r.question(); r.finish(); return q;
}
Proof candidate(const std::string& file, const Problem& q) {
    Reader r(file, "proof"); auto p = r.proof(q); r.finish(); return p;
}
Bundle restore(const std::string& file) {
    Reader r(file, "bundle"); auto q = r.question(); auto p = r.proof(q);
    r.finish(); return {std::move(q), std::move(p)};
}
void save(const std::string& file, const std::string& data) {
    std::ofstream out(file, std::ios::binary);
    out << data; out.close();
    if (!out) throw Missing("cannot write " + file);
}

// The root can itself be a type family. Its kind cannot serve as an
// object-level goal. Apply it to fresh local slots and check the identity
// at the resulting type, keeping the root's full syntactic dependencies.
static Result closure(const Decls& signature, Limits limits) {
    const auto& root = signature.back();
    Problem q{signature, {}, root.type};
    auto t = root.type;
    while (t && t->tag == Tag::pi) t = t->right;
    auto witness = c(root.name);
    if (t && t->tag == Tag::type) {
        for (t = root.type; t->tag == Tag::pi; t = t->right) {
            // Reader already assigned distinct canonical binder names.
            q.context.push_back({t->name, t->left});
            witness = witness(v(t->name));
        }
        q.goal = arrow(witness, witness);
        witness = lam("argument", witness, v("argument"));
    }
    auto r = check(q, {{}, witness}, limits);
    if (r.status == Status::abort) throw Missing(r.diagnostic);
    if (r.status == Status::reject) throw Error(r.diagnostic);
    return r;
}

Result publish(const std::string& file, const Bundle& b, const Result& verdict,
               const std::string& name, Limits limits) {
    const auto& base = b.problem.signature;
    const auto& defs = b.proof.defs;
    auto end = std::find_if(defs.begin(), defs.end(), [&](const auto& d){ return d.name == name; });
    if (verdict.status != Status::accept || end == defs.end() ||
        !std::binary_search(verdict.used.begin(), verdict.used.end(), base.size()+(end-defs.begin())))
        throw Error("expected a used derived definition");
    // Re-root at the closed definition. No source goal, local assumptions,
    // later declarations, or unrelated facts may travel with the proof.
    auto sub = base;
    sub.insert(sub.end(), defs.begin(), end+1);
    auto trace = closure(sub, limits);
    Writer w{"ipse1 module\n", {}};
    for (auto i : trace.used) if (i < base.size()) w.decl(sub[i]);
    w.out += "requires-end\n";
    for (auto i : trace.used) if (i >= base.size()) w.decl(sub[i]);
    w.out += "definitions-end\n";
    save(file, w.finish());
    return trace;
}

Result attach(Proof& p, const Problem& q, const std::string& file, Limits limits) {
    Reader r(file, "module");
    Decls requires_list, defs;
    if (r.declarations(requires_list) != "requires-end" ||
        r.declarations(defs) != "definitions-end" || defs.empty()) throw Error("malformed module");
    r.finish();
    auto it = q.signature.begin();
    for (const auto& d : requires_list) {
        while (it != q.signature.end() && it->name != d.name) ++it;
        if (it == q.signature.end()) throw Error("missing prerequisite " + d.name);
        Writer a, b;
        a.decl(d); b.decl(*it++);
        if (a.out != b.out) throw Error("changed prerequisite " + d.name);
    }
    // Check the alleged closure in isolation too. A missing prerequisite
    // must not be silently supplied by an unrelated part of the new problem.
    for (const auto& d : defs)
        if (!d.body) throw Error("import would add a primitive");
    requires_list.insert(requires_list.end(), defs.begin(), defs.end());
    auto r0 = closure(requires_list, limits);
    if (r0.used.size() != requires_list.size()) throw Error("extraneous module dependency");
    p.defs.insert(p.defs.begin(), defs.begin(), defs.end());
    return r0;
}
}
