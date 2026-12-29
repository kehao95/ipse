#pragma once
#include "kernel.hpp"

namespace horos {
struct Example {
    std::string name;
    Problem problem;
    Proof proof;
    Status expect = Status::accept;
};
std::vector<Example> spec_examples();
std::vector<Example> transfer_examples();
}
