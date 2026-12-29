#pragma once
#include "kernel.hpp"
#include <stdexcept>

namespace ipse::record {
// Data transport only. No record carries a trusted success bit.
struct Missing : std::runtime_error { using runtime_error::runtime_error; };
struct Bundle { Problem problem; Proof proof; };
std::string encode(const Problem&);
std::string encode(const Problem&, const Proof&);
std::string encode(const Bundle&);
Problem parse_question(const std::string& text);
Bundle parse_bundle(const std::string& text);
Problem question(const std::string& file);
Proof candidate(const std::string& file, const Problem&);
Bundle restore(const std::string& file);
void save(const std::string& file, const std::string& data);

// A module carries the source's required signature subset and checked
// definitions. The recipient must already authorize those declarations.
Result publish(const std::string& file, const Bundle&, const Result&, const std::string& name, Limits);
Result attach(Proof&, const Problem&, const std::string& file, Limits);
}
