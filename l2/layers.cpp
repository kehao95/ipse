// An exact finite observation of the free, scoped term grammar. The
// generator does not receive a goal, a type, a score, or a search budget.
#include "record.hpp"

#include <charconv>
#include <filesystem>
#include <iostream>
#include <map>
#include <string_view>

namespace {
using namespace ipse;
using Terms = std::vector<T>;
using Size = std::size_t;

class Grammar {
    Terms atoms{type(),kind()};
    std::vector<std::string> locals;
    std::map<std::pair<Size,Size>,Terms> layers;

    std::string name(Size i) const {
        // Local slots in record::question are _0, _1, ... . Use a
        // separate alphabet for fresh binders. No naming alternatives.
        return i < locals.size() ? locals[i] : "b" + std::to_string(i);
    }
    const Terms& generate(Size scope, Size n) {
        auto [it, fresh] = layers.try_emplace(std::pair{scope,n});
        auto& out = it->second;
        if (!fresh) return out;
        if (!n) {
            out = atoms;
            for (Size i = 0; i < scope; ++i) out.push_back(v(name(i)));
            return out;
        }
        // Every ordered split, including two references to the same term.
        for (Size i = 0; i < n; ++i) {
            const auto& left = generate(scope,i);
            const auto& right = generate(scope,n-1-i);
            const auto& bodies = generate(scope+1,n-1-i);
            for (const auto& a : left) {
                for (const auto& b : right) out.push_back(app(a,b));
                for (const auto& b : bodies) {
                    out.push_back(pi(name(scope),a,b));
                    out.push_back(lam(name(scope),a,b));
                }
            }
        }
        return out;
    }
public:
    Grammar(const std::vector<Decl>& sig, const std::vector<Binding>& ctx) {
        for (const auto& d : sig) atoms.push_back(c(d.name));
        for (const auto& d : ctx) locals.push_back(d.name);
    }
    const Terms& at(Size n) { return generate(locals.size(),n); }
};

int run(int argc, char** argv) {
    if (argc != 5 || std::string_view(argv[3]) != "--through")
        throw std::runtime_error("usage: ipse-l2 QUESTION NEW_DIRECTORY --through N");
    std::string_view text(argv[4]);
    Size through = 0;
    auto [end, ec] = std::from_chars(text.data(),text.data()+text.size(),through);
    if (ec != std::errc{} || end != text.data()+text.size())
        throw std::runtime_error("expected a natural number");
    const auto q = record::question(argv[1]);
    // Check the question even if this observation has no answers.
    const auto ok = check({q.signature,q.context,arrow(q.goal,q.goal)},
                          {{},lam("bound",q.goal,v("bound"))});
    if (ok.status == Status::abort) throw record::Missing(ok.diagnostic);
    if (ok.status != Status::accept) throw std::runtime_error(ok.diagnostic);
    const std::filesystem::path out(argv[2]);
    if (!std::filesystem::create_directory(out)) throw std::runtime_error("output already exists");
    Grammar all(q.signature,q.context);
    Size count = 0;
    for (Size n = 0;; ++n) {
        const auto& terms = all.at(n);
        const Size prior = count;
        for (const T& t : terms) {
            Proof p{{},t};
            auto r = check(q,p);
            if (r.status == Status::abort) throw record::Missing(r.diagnostic);
            if (r.status == Status::reject) continue;
            const auto file = out / (std::to_string(n)+"-"+std::to_string(count-prior)+".ipse");
            record::save(file.string(),record::encode(q,p));
            ++count;
        }
        std::cout << "layer=" << n << " candidates=" << terms.size()
                  << " answers=" << count-prior << " total=" << count << std::endl;
        if (n == through) break;
    }
    std::cout << (count ? "witnesses" : "open") << " through=" << through << '\n';
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    try { return run(argc,argv); }
    catch (const std::exception& e) {
        std::cerr << "incomplete: " << e.what() << '\n';
        return 2;
    }
}
