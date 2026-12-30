// A single append-only queue of scoped judgments. A goal observes the
// queue but never participates in its construction.
#include "judgments.hpp"
#include "record.hpp"

#include <algorithm>
#include <charconv>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string_view>

namespace {
using namespace ipse;
using Size = std::size_t;
using Fact = Judgments::Fact;
using Scope = Judgments::Scope;
using Facts = std::vector<Fact>;

void write_term(std::ostream& out, const T& term, std::vector<std::string>& names) {
    switch (term->tag) {
    case Tag::type: out << 'T'; break;
    case Tag::kind: out << 'K'; break;
    case Tag::con: out << '@' << term->name; break;
    case Tag::var: {
        const auto it = std::find(names.rbegin(), names.rend(), term->name);
        if (it == names.rend()) throw std::logic_error("lost binding in network");
        out << '#' << names.size()-1-(it-names.rbegin());
        break;
    }
    case Tag::app: case Tag::pi: case Tag::lam: {
        const auto tag = term->tag;
        out << (tag == Tag::app ? 'A' : tag == Tag::pi ? 'P' : 'L') << ' ';
        write_term(out, term->left, names);
        out << ' ';
        if (tag != Tag::app) names.push_back(term->name);
        write_term(out, term->right, names);
        if (tag != Tag::app) names.pop_back();
        break;
    }
    }
}

class Network {
    struct Context {
        std::vector<std::string> names;
        std::optional<Fact> domain;
        Size offset; // constructors needed to close all enclosing binders
        Facts seen;
    };
    struct Entry {
        Scope scope;
        Size size;
        bool function, domain;
    };
    Judgments& rules;
    Size declarations;
    std::deque<Context> scopes;
    std::deque<Entry> queue;
    Size cursor = 0;
    Size through;
    std::ostream* trace;

    void publish(Scope scope, Size n, Fact f, std::string_view rule,
                 std::optional<Fact> left = {}, std::optional<Fact> right = {}) {
        if (f.id != queue.size()) throw std::logic_error("unordered fact");
        const auto arg = rules.argument_type(f);
        const bool domain = rules.is_domain(f);
        queue.push_back({scope,n,arg.has_value(),domain});
        if (!trace) return;
        auto& log = *trace;
        auto& names = scopes.at(scope.id).names;
        log << "fact\t" << f.id << '\t' << scope.id << '\t' << n << '\t' << rule << '\t';
        if (left) log << left->id;
        log << '\t';
        if (right) log << right->id;
        log << '\t';
        write_term(log, rules.term(f), names);
        log << '\t';
        write_term(log, rules.type_of(f), names);
        log << '\n';
        if (arg) {
            log << "need\t" << f.id << "\tapp\t";
            write_term(log, *arg, names);
            log << '\n';
        }
        if (domain) {
            log << "need\t" << f.id << "\tpi\tbody has sort Type or Kind\n";
            log << "need\t" << f.id << "\tlam\tbody type has a sort\n";
        }
    }

    void seed(Scope s) {
        publish(s, 0, rules.universe(s), "universe");
        for (Size i = 0; i < declarations; ++i)
            publish(s, 0, rules.constant(s, i), "constant");
        for (Size i = 0; i < scopes.at(s.id).names.size(); ++i)
            publish(s, 0, rules.variable(s, i), "variable");
    }

    // Both directions, including the diagonal once. Order by earlier ID,
    // then by which position the current fact occupies.
    bool apply(Fact f, Fact u, std::ostream& row) {
        const auto& fn = queue.at(f.id);
        const auto& arg = queue.at(u.id);
        const Size n = fn.size + arg.size + 1;
        if (!fn.function || fn.scope.id != arg.scope.id ||
            n > through - scopes.at(fn.scope.id).offset) return false;
        auto result = rules.meet(f,u);
        if (!result) return false;
        publish(fn.scope, n, *result, "app", f, u);
        row << " app " << f.id << ' ' << u.id;
        return true;
    }

    // Reconstruct successful applications from their premises. Never trust
    // a stored judgment, and do not search through the failed pairs again.
    void replay_apps(const std::string& line, std::ostream& row) {
        std::istringstream in(line);
        std::string op;
        Size i, count;
        if (!(in >> op >> i >> count) || op != "step" || i != cursor || count != size())
            throw std::runtime_error("queue cursor mismatch");
        std::optional<std::pair<Size,bool>> last;
        while (in >> op && op == "app") {
            Size f,u;
            if (!(in >> f >> u) || std::max(f,u) != cursor)
                throw std::runtime_error("invalid application operands");
            const auto key = std::pair{std::min(f,u), f != cursor};
            if ((last && key <= *last) || !apply({f},{u},row))
                throw std::runtime_error("invalid application in queue");
            last = key;
        }
    }

public:
    Network(Judgments& judgments, const Problem& q,
            Size limit = std::numeric_limits<Size>::max(), std::ostream* log = nullptr)
        : rules(judgments), declarations(q.signature.size()), through(limit), trace(log) {
        Context context{{},{},0,{}};
        for (const auto& x : q.context) context.names.push_back(x.name);
        if (trace) *trace << "ipse-l2-network\t1\nscope\t0\t\t\t" << context.names.size() << '\n';
        scopes.push_back(std::move(context));
        seed(Judgments::root);
    }
    Size size() const { return queue.size(); }
    Size processed() const { return cursor; }
    Size cost(Fact f) const { return queue.at(f.id).size; }
    bool root(Fact f) const { return queue.at(f.id).scope.id == Judgments::root.id; }

    std::string step(const std::string* replay = nullptr) {
        if (cursor == size()) throw std::runtime_error("queue exhausted");
        std::ostringstream row;
        row.exceptions(std::ios::failbit | std::ios::badbit);
        row << "step " << cursor << ' ' << size();
        const Fact here{cursor};
        const auto entry = queue.at(cursor);
        auto& ctx = scopes.at(entry.scope.id);
        ctx.seen.push_back(here);
        if (replay) {
            replay_apps(*replay, row);
        } else if (entry.size < through - ctx.offset) {
            for (auto old : ctx.seen) {
                apply(here,old,row);
                if (old.id != cursor) apply(old,here,row);
            }
        }

        // The only domain allowed to close a body is the exact fact that
        // opened this scope. It was necessarily processed before the body.
        if (ctx.domain) {
            const Fact a = *ctx.domain;
            for (Tag tag : {Tag::pi,Tag::lam}) {
                if (auto result = rules.meet(tag,a,here)) {
                    const char* rule = tag == Tag::pi ? "pi" : "lam";
                    publish(queue[a.id].scope, cost(a)+entry.size+1, *result, rule, a, here);
                    row << ' ' << rule << ' ' << a.id << ' ' << cursor;
                }
            }
        }
        if (entry.domain && entry.size < through - ctx.offset) {
            auto [scope,name] = rules.extend(here);
            auto names = ctx.names;
            names.push_back(std::move(name));
            if (trace) *trace << "scope\t" << scope.id << '\t' << entry.scope.id << '\t'
                              << cursor << '\t' << names.size() << '\n';
            scopes.push_back({std::move(names),here,ctx.offset+entry.size+1,{}});
            row << " scope " << scope.id;
            seed(scope);
        }
        row << " end " << size();
        if (replay && *replay != row.str()) throw std::runtime_error("queue step mismatch");
        ++cursor;
        return row.str();
    }
};

// The ordered environment is part of the record. The observer's goal is not.
std::string header(const Problem& q, Size seeds) {
    const auto text = record::encode(q);
    const auto begin = text.find('\n') + 1;
    return "ipse1 queue\n" + text.substr(begin,text.rfind("\ngoal ")+1-begin)
           + "root " + std::to_string(seeds) + "\n";
}

void advance(Network& net, const Problem& q, const std::filesystem::path& path, Size steps) {
    const auto prefix = header(q,net.size());
    std::string tail;
    const bool exists = std::filesystem::exists(path);
    if (exists) {
        std::ifstream in(path,std::ios::binary);
        std::string first(prefix.size(),'\0');
        if (!in.read(first.data(),first.size()) || first != prefix)
            throw std::runtime_error("queue environment mismatch");
        std::string row;
        while (std::getline(in,row)) {
            if (in.eof()) { tail = row; break; }
            net.step(&row);
        }
        if (!in.eof() || in.bad()) throw std::runtime_error("cannot read queue");
    }
    const Size prior = net.processed();
    if (steps || !exists) {
        std::ofstream out(path,std::ios::app | std::ios::binary);
        out.exceptions(std::ios::failbit | std::ios::badbit);
        if (!exists) out << prefix << std::flush;
        for (Size i = 0; i < steps && net.processed() < net.size(); ++i) {
            const auto row = net.step();
            // A newline commits one step. Complete a torn final line only
            // if its bytes agree with the freshly derived next step.
            if (!row.starts_with(tail)) throw std::runtime_error("invalid queue tail");
            out << row.substr(tail.size()) << '\n' << std::flush;
            tail.clear();
        }
        out.close();
    }
    if (!tail.empty()) throw std::runtime_error("unfinished queue step");
    std::cout << "resumed=" << prior << " cursor=" << net.processed()
              << " judgments=" << net.size() << " pending=" << net.size()-net.processed() << '\n';
}

Size readout(const Network& net, Judgments& rules, const Problem& q,
             const std::filesystem::path& out, bool layers) {
    struct Count { Size judgments = 0, answers = 0; };
    std::map<Size, Count> counts;
    Size total = 0;
    for (Size i = 0; i < net.size(); ++i) {
        Fact f{i};
        if (!net.root(f)) continue;
        auto& count = counts[net.cost(f)];
        ++count.judgments;
        if (!rules.answers(f)) continue;
        const Proof p{{},rules.term(f)};
        const auto checked = check(q,p);
        if (checked.status != Status::accept) throw checked;
        if (!out.empty()) {
            auto name = std::to_string(net.cost(f))+"-"+std::to_string(count.answers)+".ipse";
            record::save((out/name).string(),record::encode(q,p));
        }
        if (!layers) std::cout << "answer=" << i << '\n';
        ++count.answers;
        ++total;
    }
    if (layers) {
        Size running = 0;
        for (auto [n,c] : counts) {
            running += c.answers;
            std::cout << "layer=" << n << " judgments=" << c.judgments
                      << " answers=" << c.answers << " total=" << running << '\n';
        }
    }
    return total;
}

int run(int argc, char** argv) {
    const std::string_view mode = argc >= 4 ? argv[3] : "";
    const bool layers = mode == "--through";
    if (!((layers && argc == 5) || (mode == "--steps" && (argc == 5 || argc == 6))))
        throw std::runtime_error("usage: ipse-l2 QUESTION NEW_DIRECTORY --through N\n"
                                 "       ipse-l2 QUESTION QUEUE.ipse --steps N [NEW_ANSWER_DIRECTORY]");
    std::string_view text(argv[4]);
    Size limit = 0;
    const auto [end, ec] = std::from_chars(text.data(), text.data()+text.size(), limit);
    if (ec != std::errc{} || end != text.data()+text.size())
        throw std::runtime_error("expected a natural number");
    const auto q = record::question(argv[1]);
    Judgments rules(q);
    const std::filesystem::path out = layers ? argv[2] : argc == 6 ? argv[5] : "";
    if (!out.empty() && !std::filesystem::create_directory(out))
        throw std::runtime_error("output already exists");
    if (layers) {
        std::ofstream graph(out / "network.tsv");
        graph.exceptions(std::ios::failbit | std::ios::badbit);
        Network all(rules,q,limit,&graph);
        while (all.processed() < all.size()) all.step();
        graph.close();
        auto count = readout(all,rules,q,out,true);
        std::cout << (count ? "witnesses" : "open") << " through=" << limit << '\n';
    } else {
        Network all(rules,q);
        advance(all,q,argv[2],limit);
        auto count = readout(all,rules,q,out,false);
        std::cout << (count ? "witnesses" : "open") << " cursor=" << all.processed() << '\n';
    }
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    try { return run(argc, argv); }
    catch (const ipse::Result& r) {
        std::cerr << "incomplete: " << r.diagnostic << '\n';
        return 2;
    }
    catch (const std::exception& e) {
        std::cerr << "incomplete: " << e.what() << '\n';
        return 2;
    }
}
