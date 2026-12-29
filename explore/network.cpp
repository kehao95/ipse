// Check the network itself without a Lean installation. Each slice is a
// fresh Horn problem. Its rules are assumptions; their payloads and the
// instantiations carried by cross-slice links need a separate verifier.
#include "kernel.hpp"

#include <charconv>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>

namespace {
using namespace horos;
using View = std::string_view;
using Index = std::size_t;
struct Abort { const char* reason; };
[[noreturn]] void reject(const char* reason) { throw std::runtime_error(reason); }

// Check framing and UTF-8, leaving the contents of each payload opaque.
void validate(View s) {
    for (Index i = 0; i < s.size();) {
        unsigned char b = s[i++];
        if (b == '\r' || b == 0) reject("invalid line");
        if (b < 128) continue;
        if (b < 0xc2 || b > 0xf4) reject("invalid UTF-8");
        unsigned n = b < 0xe0 ? 1 : b < 0xf0 ? 2 : 3;
        unsigned cp = b & (0x3f >> n);
        for (unsigned j = 0; j < n; ++j) {
            if (i >= s.size() || (s[i] & 0xc0) != 0x80) reject("invalid UTF-8");
            cp = (cp << 6) | (s[i++] & 0x3f);
        }
        if ((n == 2 && cp < 0x800) || (n == 3 && cp < 0x10000) ||
            (cp >= 0xd800 && cp <= 0xdfff) || cp > 0x10ffff) reject("invalid UTF-8");
    }
}

struct Input {
    std::ifstream in;
    std::string buffer;
    Index line = 0, remaining = 1024ULL * 1024 * 1024;
    explicit Input(const char* path) : in(path, std::ios::binary) {
        if (!in) throw Abort{"cannot open network"};
    }
    bool more() {
        if (in.peek() != EOF) return true;
        if (in.bad()) throw Abort{"read error"};
        return false;
    }
    View next() {
        ++line;
        buffer.clear();
        for (;;) {
            if (remaining == 0) throw Abort{"file budget"};
            --remaining;
            int b = in.get();
            if (b == EOF) throw Abort{"truncated network (LF required)"};
            if (b == '\n') break;
            if (buffer.size() >= 32 * 1024 * 1024) throw Abort{"line budget"};
            buffer.push_back(static_cast<char>(b));
        }
        validate(buffer);
        return buffer;
    }
};

View word(View& s) {
    auto i = s.find(' ');
    if (s.empty() || i == 0 || i == s.size()-1) reject("missing field");
    auto w = s.substr(0,i);
    s.remove_prefix(i == View::npos ? s.size() : i+1);
    return w;
}

Index number(View s) {
    Index n;
    const auto end = s.data()+s.size();
    auto r = std::from_chars(s.data(),end,n);
    if (r.ec != std::errc{} || r.ptr != end) reject("invalid index");
    return n;
}

void payload(View s) {
    if (s.find_first_not_of(" \t") == View::npos) reject("empty payload");
}

struct Edge {
    std::vector<Index> inputs;
    bool external = false, nonroot = false, used = false;
};

struct Network {
    // Each published edge records whether it came from below its source root.
    using Exports = std::map<Index,bool>;
    std::vector<Exports> published;
    Index open = 0, exports = 0, candidates = 0, distinct = 0, uses = 0, nested = 0;
    Index items = 0, work = 0, data = 0;

    void charge(Index n) {
        if (n > 4'000'000-items) throw Abort{"network budget"};
        items += n;
    }

    void source(View via, Edge& e) {
        if (via == "-") return;
        auto slash = via.find('/');
        if (slash == View::npos) reject("invalid source");
        auto s = number(via.substr(0,slash));
        auto k = number(via.substr(slash+1));
        if (s >= published.size()) reject("source must be earlier");
        auto it = published[s].find(k);
        if (it == published[s].end()) reject("unpublished source edge");
        e.external = true;
        e.nonroot = it->second;
        ++candidates;
    }

    // Consume exactly one preorder subtree. Count *occurrences*, even if
    // another branch refers to the same edge. Kernel typing checks every
    // input in order and the root judgment J0.
    T tree(View& row, std::vector<Edge>& edges, Index depth, Index& size) {
        auto k = number(word(row));
        if (k >= edges.size()) reject("invalid tree edge");
        auto& e = edges[k];
        if (e.external) {
            ++uses;
            if (!e.used) ++distinct;
            if (e.nonroot) ++nested;
        }
        e.used = true;
        Index d = depth + e.inputs.size();
        size += 1 + e.inputs.size();
        if (size > Limits{}.nodes) throw Abort{"tree budget"};
        if (d > Limits{}.depth) throw Abort{"tree depth"};
        charge(1);
        T result = c("R"+std::to_string(k));
        while (d > depth) result = result(tree(row,edges,d--,size));
        return result;
    }

    void slice(Input& input, View row) {
        auto n = number(word(row));
        if (!n) reject("empty slice");
        payload(row);
        charge(n);
        if (published.size() >= 100'000) throw Abort{"slice budget"};
        if (n > Limits{}.nodes) throw Abort{"node budget"};
        auto atom = [n](Index i) {
            if (i >= n) reject("invalid node");
            return c("J"+std::to_string(i));
        };
        Problem q{{},{},atom(0)};
        for (Index j = 0; j < n; ++j) {
            row = input.next();
            if (word(row) != "node") reject("expected node");
            payload(row);
            q.signature.push_back({atom(j)->name,type()});
        }
        std::vector<Edge> edges;
        Index size = n;
        row = input.next();
        while (row.starts_with("edge ")) {
            word(row);
            T ty = atom(number(word(row)));
            Index arity = number(word(row));
            if (arity > Limits{}.depth) throw Abort{"arity budget"};
            size += 1 + 2*arity;
            if (size > Limits{}.nodes) throw Abort{"signature budget"};
            charge(1 + arity);
            Edge e;
            for (Index i = 0; i < arity; ++i) e.inputs.push_back(number(word(row)));
            source(word(row),e);
            payload(row);
            for (auto it=e.inputs.rbegin(); it!=e.inputs.rend(); ++it)
                ty = arrow(atom(*it),ty);
            q.signature.push_back(assume("R"+std::to_string(edges.size()),ty));
            edges.push_back(std::move(e));
            row = input.next();
        }
        Index root = 0;
        if (row == "open") ++open;
        else {
            if (word(row) != "tree") reject("expected tree or open");
            auto copy = row;
            root = number(word(copy));
            auto term = tree(row,edges,0,size);
            if (!row.empty()) reject("extra tree edges");
            auto r = check(q,{{},term});
            work += r.steps;
            if (work > 100'000'000) throw Abort{"kernel work budget"};
            if (r.status == Status::abort) throw Abort{"kernel limit"};
            if (r.status != Status::accept) throw std::runtime_error(r.diagnostic);
        }
        Exports emitted;
        row = input.next();
        while (row.starts_with("export ")) {
            word(row);
            auto k = number(word(row));
            payload(row);
            if (k >= edges.size() || !edges[k].used) reject("export outside tree");
            if (!emitted.emplace(k, k != root).second) reject("duplicate export");
            ++exports;
            row = input.next();
        }
        if (row != "end") reject("expected end");
        published.push_back(std::move(emitted));
    }

    void run(Input& in) {
        if (in.next() != "horos1 network") reject("expected horos1 network");
        while (in.more()) {
            auto row = in.next();
            auto kind = word(row);
            if (kind == "slice") slice(in,row);
            else if (kind == "data") {
                if (word(row).find_first_of("\t\v\f") != View::npos) reject("invalid data name");
                payload(row);
                charge(1);
                ++data;
            } else reject("expected slice or data");
        }
        if (published.empty()) reject("no slices");
        std::cout << "structure accepted slices=" << published.size()
                  << " closed=" << published.size()-open << " open=" << open
                  << " exports=" << exports << " candidate_refs=" << candidates
                  << " selected_refs=" << distinct << " used_refs=" << uses
                  << " nonroot_refs=" << nested
                  << " rules=assumed payload=opaque instantiation=unchecked data=" << data << '\n';
    }
};
}

int main(int argc, char** argv) try {
    if (argc != 2) throw Abort{"usage: network FILE.horos"};
    Input input(argv[1]);
    try {
        Network{}.run(input);
        return 0;
    } catch (const std::runtime_error& e) {
        std::cerr << "reject line " << input.line << ": " << e.what() << '\n';
        return 1;
    }
} catch (const Abort& e) {
    std::cerr << "abort " << e.reason << '\n';
    return 2;
} catch (const std::bad_alloc&) {
    std::cerr << "abort memory\n";
    return 2;
}
