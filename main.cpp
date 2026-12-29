#include "record.hpp"

#include <charconv>
#include <chrono>
#include <iostream>
#include <string_view>

namespace {
using namespace horos;
int usage() {
    std::cerr << "horos check QUESTION PROOF [--use MODULE] [--save BUNDLE] [--steps N]\n"
                 "horos replay QUESTION BUNDLE [--steps N]\n"
                 "horos export QUESTION BUNDLE NAME MODULE\n";
    return 2;
}

int run(int argc, char** argv) {
    if (argc < 4) return usage();
    const std::string action = argv[1];
    const bool publish = action == "export";
    if (action != "check" && action != "replay" && !publish) return usage();
    if (publish && argc != 6) return usage();
    std::string save, use;
    Limits limit;
    for (int i = 4; !publish && i < argc; i += 2) {
        if (i+1 == argc) return usage();
        std::string_view flag(argv[i]), value(argv[i+1]);
        if (value.empty()) return usage();
        if (flag == "--steps") {
            auto end = value.data()+value.size();
            auto x = std::from_chars(value.data(), end, limit.steps);
            if (x.ec != std::errc{} || x.ptr != end) return usage();
        } else if (action == "check" && flag == "--save" && save.empty()) save = value;
        else if (action == "check" && flag == "--use" && use.empty()) use = value;
        else return usage();
    }

    const auto begin = std::chrono::steady_clock::now();
    record::Bundle b;
    Result module{};
    b.problem = record::question(argv[2]);
    const auto& q = b.problem;
    if (action == "check") {
        b.proof = record::candidate(argv[3], q);
        if (!use.empty()) {
            module = record::attach(b.proof, q, use, limit);
            limit.steps -= module.steps;
        }
    } else {
        auto received = record::restore(argv[3]);
        if (record::encode(q) != record::encode(received.problem))
            throw std::runtime_error("question mismatch");
        b.proof = std::move(received.proof);
    }
    const auto r = check(q, b.proof, limit);
    if (r.status != Status::accept) {
        const bool aborted = r.status == Status::abort;
        std::cerr << (aborted ? "abort " : "reject ") << r.diagnostic << '\n';
        return aborted ? 2 : 1;
    }
    if (!save.empty()) record::save(save, record::encode(b));
    if (publish) {
        limit.steps -= r.steps;
        module = record::publish(argv[5], b, r, argv[4], limit);
    }
    const auto elapsed = std::chrono::duration_cast<std::chrono::microseconds>(
                            std::chrono::steady_clock::now()-begin).count();
    std::cout << "accept steps=" << (r.steps+module.steps) << " nodes=" << (r.nodes+module.nodes)
              << " module_steps=" << module.steps << " elapsed_us=" << elapsed << '\n';
    for (const auto& d : q.signature) if (!d.body)
        std::cout << "allowed " << (d.assumption ? "assumption " : "symbol ") << d.name << '\n';
    for (auto i : r.used) {
        const auto& d = i < q.signature.size() ? q.signature[i] : b.proof.defs[i-q.signature.size()];
        std::cout << "used " << (d.body ? "definition " : d.assumption ? "assumption " : "symbol ")
                  << d.name << '\n';
    }
    for (auto i : r.locals) std::cout << "used local " << i << '\n';
    return 0;
}
}

int main(int argc, char** argv) try {
    return run(argc, argv);
} catch (const horos::record::Missing& e) {
    std::cerr << "abort " << e.what() << '\n'; return 2;
} catch (const std::bad_alloc&) {
    std::cerr << "abort memory budget\n"; return 2;
} catch (const std::runtime_error& e) {
    std::cerr << "reject " << e.what() << '\n'; return 1;
}
