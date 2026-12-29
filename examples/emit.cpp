// Fixture generator. The standalone verifier links none of this code.
#include "examples.hpp"
#include "record.hpp"
#include <filesystem>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    using namespace horos;
    std::filesystem::create_directories(argv[1]);
    for (auto make_cases : {spec_examples, transfer_examples}) {
        for (const auto& e : make_cases()) {
            const auto base = (std::filesystem::path(argv[1]) / e.name).string();
            record::save(base+".question", record::encode(e.problem));
            record::save(base+".proof", record::encode(e.problem, e.proof));
            std::cout << e.name << ' ' << (e.expect == Status::accept ? 0 :
                                             e.expect == Status::reject ? 1 : 2) << '\n';
        }
    }
}
