// Bounded witness search for History.System.refineAt. The observer receives
// only a scalar reading of a word. It cannot inspect the counting algorithm.
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Count = std::uint64_t;
using Row = std::vector<Count>;
constexpr std::string_view alphabet = "01";

unsigned number(std::string_view s) {
    unsigned n;
    auto end = s.data() + s.size();
    auto [p, ec] = std::from_chars(s.data(), end, n);
    if (ec != std::errc{} || p != end) throw std::runtime_error("invalid nonnegative bound");
    return n;
}

// Only this function knows what is measured. Count increasing embeddings,
// not substrings. The scratch counters never survive a single observation.
Count read(std::string_view pattern, const std::string& word, Count& work) {
    const Count cost = (word.size() + 1) * (1 + std::min(pattern.size(), word.size()));
    if (cost > work) throw std::runtime_error("observation budget exhausted");
    work -= cost;
    if (pattern.size() > word.size()) return 0;
    Row counts(pattern.size() + 1);
    counts.front() = 1;
    for (char b : word)
        for (auto i = pattern.size(); i != 0; --i)
            if (pattern[i - 1] == b) {
                if (std::numeric_limits<Count>::max() - counts[i] < counts[i - 1])
                    throw std::runtime_error("count overflow");
                counts[i] += counts[i - 1];
            }
    return counts.back();
}

struct Split {
    char letter;
    std::string left, right;
};

template<class Observe>
std::optional<Split> split(const Observe& observe, unsigned length) {
    // Words in shortlex order. One representative per current class suffices
    // to detect any failure of a next observation to factor through that class.
    std::map<Row, std::string> first;
    for (Count code = 1; code < (Count{2} << length); ++code) {
        std::string u(std::bit_width(code) - 1, '0');
        for (std::size_t i = 0; i < u.size(); ++i)
            if ((code >> i) & 1) u[u.size() - i - 1] = '1';
        auto [it, fresh] = first.try_emplace(observe(u), u);
        if (!fresh)
            for (char a : alphabet)
                if (observe(it->second + a) != observe(u + a))
                    return Split{a, it->second, u};
    }
    return std::nullopt;
}

std::string show(const std::string& u) { return u.empty() ? "_" : u; }
}

int main(int argc, char** argv) try {
    if (argc != 5) throw std::runtime_error("usage: observe PATTERN MAX_LEN MAX_STEPS OUTPUT");
    const std::string_view pattern = argv[1];
    if (pattern.find_first_not_of(alphabet) != pattern.npos)
        throw std::runtime_error("pattern must contain only bits");
    const unsigned length = number(argv[2]), steps = number(argv[3]);
    if (length > 62) throw std::runtime_error("word index capacity exceeded");
    Count work = 50'000'000;
    std::vector<std::string> suffixes{""};
    auto observe = [&](const std::string& u) {
        Row row;
        for (const auto& s : suffixes) row.push_back(read(pattern, u + s, work));
        return row;
    };
    std::vector<Split> trace;
    while (trace.size() < steps) {
        auto hit = split(observe, length);
        if (!hit) break;
        trace.push_back(*hit);
        // Flatten (pi(u), pi(u ++ [a])) without prescribing any coordinates.
        const auto n = suffixes.size();
        for (std::size_t i = 0; i < n; ++i) suffixes.push_back(hit->letter + suffixes[i]);
    }
    std::ofstream out;
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out.open(argv[4]);
    for (const auto& e : trace)
        out << e.letter << ' ' << show(e.left) << ' ' << show(e.right) << '\n';
    out.close();
    std::cout << "splits=" << trace.size() << " max_len=" << length
              << " stop=" << (trace.size() < steps ? "no_split_in_sample" : "step_limit") << '\n';
} catch (const std::exception& e) {
    std::cerr << "abort " << e.what() << '\n';
    return 2;
}
