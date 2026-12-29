// Untrusted proof search on the same records as the standalone verifier.
// Failure means only that this procedure did not construct a proof.
#include "record.hpp"
#include "proof_search.hpp"

#include <cerrno>
#include <charconv>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string_view>

namespace {
using namespace ipse;
using namespace ipse::proof_search;

// An interrupted search must never replace the question or another record,
// even if two paths alias. Replaying identical output is idempotent.
void deliver(const char* path, const std::string& data) {
    if (auto* file = std::fopen(path,"wbx")) {
        const auto n = std::fwrite(data.data(),1,data.size(),file);
        if (std::fclose(file) != 0 || n != data.size())
            throw record::Missing("incomplete output");
        return;
    }
    if (errno != EEXIST) throw record::Missing("cannot create output");
    std::error_code ec;
    if (std::filesystem::is_regular_file(path,ec) && std::filesystem::file_size(path,ec) == data.size()) {
        std::ifstream previous(path,std::ios::binary);
        std::string bytes(data.size(),'\0');
        if (previous.read(bytes.data(),bytes.size()) && bytes == data &&
            previous.peek() == EOF && !previous.bad()) return;
    }
    throw std::runtime_error("output already exists with different content");
}

int run(int argc, char** argv) {
    std::size_t budget = 1'000'000;
    if (argc == 5 && std::string_view(argv[3]) == "--steps") {
        const std::string_view n = argv[4];
        const auto end = n.data()+n.size();
        auto result = std::from_chars(n.data(), end, budget);
        if (result.ec != std::errc{} || result.ptr != end) throw std::runtime_error("invalid --steps");
    } else if (argc != 3) throw std::runtime_error("usage: prove QUESTION PROOF [--steps N]");
    const auto q = record::question(argv[1]);
    // Typecheck the input independently of whether search finds anything.
    // J → J can be checked without adding anything to the problem.
    auto validation = check({q.signature,q.context,arrow(q.goal,q.goal)},
                            {{},lam("hyp",q.goal,v("hyp"))});
    if (validation.status == Status::reject)
        throw std::runtime_error("invalid question: " + validation.diagnostic);
    if (validation.status == Status::abort) {
        std::cerr << "unresolved question budget " << validation.diagnostic << '\n';
        return 2;
    }
    Search s{budget};
    try {
        Proof p{{},s.run(q)};
        if (p.term) {
            const auto r = check(q, p);
            if (r.status == Status::accept) {
                deliver(argv[2], record::encode(q, p));
                std::cout << "proved steps=" << s.steps << " checked=" << r.steps << '\n';
                return 0;
            }
            std::cerr << "candidate " << r.diagnostic << '\n';
        }
        std::cerr << (s.clipped ? "unresolved depth" : "unresolved search")
                  << " steps=" << s.steps << '\n';
    } catch (Limit&) {
        std::cerr << "unresolved budget steps=" << s.steps << '\n';
    }
    return 2;
}
}

int main(int argc, char** argv) try {
    return run(argc,argv);
} catch (const ipse::record::Missing& e) {
    std::cerr << "unresolved " << e.what() << '\n';
    return 2;
} catch (const std::bad_alloc&) {
    std::cerr << "unresolved memory\n";
    return 2;
} catch (const std::runtime_error& e) {
    std::cerr << "error " << e.what() << '\n';
    return 1;
}
