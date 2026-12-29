#include "kernel.hpp"
#include "record.hpp"

#include <filesystem>
#include <iostream>

namespace {
using namespace horos;
using record::Bundle;

const T vertex = c("Vertex"), connected = c("Connected");

std::vector<Decl> rules() {
    const T x = v("x"), y = v("y"), z = v("z");
    return {
        {"Vertex", type()},
        {"Connected", arrow(vertex, arrow(vertex, type()))},
        assume("Reverse", pi({{"x", vertex}, {"y", vertex}},
            arrow(connected(x, y), connected(y, x)))),
        assume("Chain", pi({{"x", vertex}, {"y", vertex}, {"z", vertex}},
            arrow(connected(x, y), arrow(connected(y, z), connected(x, z)))))
    };
}

Bundle source() {
    auto sig = rules();
    const T a = c("A"), b = c("B"), d = c("D");
    sig.insert(sig.end(), {
        {"A", vertex}, {"B", vertex}, {"D", vertex},
        assume("BA", connected(b, a)), assume("BD", connected(b, d))
    });
    return {{sig, {}, connected(a, d)},
            {{}, c("Chain")(a, b, d, c("Reverse")(b, a, c("BA")), c("BD"))}};
}

Bundle other() {
    auto sig = rules();
    const T p = c("P"), q = c("Q"), r = c("Next")(q);
    sig.insert(sig.end(), {
        {"P", vertex}, {"Q", vertex}, {"Next", arrow(vertex, vertex)},
        assume("QP", connected(q, p)), assume("QR", connected(q, r))
    });
    return {{sig, {}, connected(p, r)},
            {{}, c("Chain")(p, q, r, c("Reverse")(q, p, c("QP")), c("QR"))}};
}

// Keep the goal and reverse the second given edge. Both rules still apply,
// but their nesting in this concrete proof is reversed.
Bundle different() {
    auto sig = rules();
    const T p = c("P"), q = c("Q"), r = c("Next")(q);
    sig.insert(sig.end(), {
        {"P", vertex}, {"Q", vertex}, {"Next", arrow(vertex, vertex)},
        assume("QP", connected(q, p)), assume("RQ", connected(r, q))
    });
    return {{sig, {}, connected(p, r)},
            {{}, c("Reverse")(r, p, c("Chain")(r, q, p, c("RQ"), c("QP")))}};
}

void write_case(const std::filesystem::path& path, const Bundle& b) {
    const auto result = check(b.problem, b.proof);
    if (result.status != Status::accept)
        throw std::runtime_error(path.string() + ": " + result.diagnostic);
    record::save(path.string() + ".question", record::encode(b.problem));
    record::save(path.string() + ".bundle", record::encode(b));
}
} // namespace

int main(int argc, char** argv) try {
    if (argc != 2) {
        std::cerr << "usage: control OUTPUT_DIR\n";
        return 2;
    }
    const std::filesystem::path out(argv[1]);
    std::filesystem::create_directories(out);
    write_case(out / "source", source());
    write_case(out / "other", other());
    write_case(out / "different", different());
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
