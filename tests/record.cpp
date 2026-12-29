#include "record.hpp"

#include <filesystem>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {

using namespace horos;
namespace fs = std::filesystem;

void require(bool condition, std::string_view label) {
    if (!condition) throw std::runtime_error(std::string(label));
}

enum class Failure { rejected, missing };

template<class F>
void expect_failure(std::string_view label, F attempt, Failure disposition = Failure::rejected) {
    try {
        attempt();
    } catch (const record::Missing&) {
        require(disposition == Failure::missing, label);
        return;
    } catch (const std::runtime_error&) {
        require(disposition == Failure::rejected, label);
        return;
    }
    throw std::runtime_error(std::string(label) + " unexpectedly accepted");
}

fs::path fresh_directory(const fs::path& parent) {
    for (int i = 0; i < 100; ++i) {
        const auto path = parent / ("record-test-" + std::to_string(i));
        if (fs::create_directory(path)) return path;
    }
    throw std::runtime_error("could not create a fresh record test directory");
}

void writer_boundaries() {
    const auto D = c("D"), a = c("a"), F = c("F");
    const Problem q{{{"D", type()}, {"a", D}, {"F", arrow(D, type())}}, {{"x", D}}, D};
    const auto encode_term = [&](T term) { return record::encode(q, {{}, term}); };

    expect_failure("unknown node tag", [&] { encode_term(make(static_cast<Tag>(99))); });
    expect_failure("constant with hidden child", [&] { encode_term(make(Tag::con, "a", D)); });
    expect_failure("variable with hidden child", [&] { encode_term(make(Tag::var, "x", {}, D)); });
    expect_failure("sort with hidden name", [&] { encode_term(make(Tag::type, "ignored")); });
    expect_failure("application with hidden name", [&] {
        encode_term(make(Tag::app, "ignored", lam("x", D, v("x")), a));
    });
    expect_failure("binary node without an argument", [&] { encode_term(app(a, {})); });
    expect_failure("absent proof term", [&] { encode_term({}); }, Failure::missing);

    expect_failure("invalid constant name", [&] { encode_term(c("bad/name")); });
    expect_failure("invalid lambda binder name", [&] { encode_term(lam("bad/name", D, a)); });
    expect_failure("binder cannot occur in its own annotation", [&] {
        encode_term(lam("next", F(v("next")), a));
    });
    expect_failure("definition cannot capture a problem local", [&] {
        record::encode(q, {{{"open", D, v("x")}}, a});
    });

    auto malformed = q;
    malformed.context[0].name = "bad name";
    expect_failure("invalid local name in question", [&] { record::encode(malformed); });
    expect_failure("invalid unused local name in proof context", [&] {
        record::encode(malformed, {{}, a});
    });
    malformed = q;
    malformed.context[0].name.clear();
    expect_failure("empty local name", [&] { record::encode(malformed); });
    malformed = q;
    malformed.context[0].type = F(v("x"));
    expect_failure("local type cannot refer to its own slot", [&] { record::encode(malformed); });
}

void round_trip(const fs::path& dir) {
    const auto D = c("D"), F = c("F");
    const auto signature = std::vector<Decl>{{"D", type()}, {"F", arrow(D, type())}};
    const auto family = F(v("outer"));
    const Problem q{signature, {{"outer", D}, {"witness", family}}, arrow(family, family)};
    const Proof p{{}, lam("outer", family, v("outer"))};

    const auto renamed_family = F(v("index"));
    const Problem renamed{signature, {{"index", D}, {"given", renamed_family}},
                          pi("parameter", renamed_family, renamed_family)};
    const Proof renamed_proof{{}, lam("renamed", renamed_family, v("renamed"))};
    const auto question_text = record::encode(q);
    const auto proof_text = record::encode(q, p);
    require(question_text == record::encode(renamed), "question encoding is alpha-invariant");
    require(proof_text == record::encode(renamed, renamed_proof), "proof encoding is alpha-invariant");
    require(proof_text == "horos1 proof\nterm L A @F #0 #2\nend\n",
            "shadowed name denotes the outside slot in the annotation and the inside slot in the body");

    const auto q_file = (dir / "question").string();
    const auto p_file = (dir / "proof").string();
    const auto b_file = (dir / "bundle").string();
    record::save(q_file, question_text);
    record::save(p_file, proof_text);
    record::save(b_file, record::encode(record::Bundle{q, p}));
    const auto decoded_question = record::question(q_file);
    const auto decoded_proof = record::candidate(p_file, decoded_question);
    const auto decoded_bundle = record::restore(b_file);
    require(record::encode(decoded_question) == question_text, "question survives transport");
    require(record::encode(decoded_question, decoded_proof) == proof_text, "proof survives transport");
    require(record::encode(decoded_bundle) == record::encode(record::Bundle{renamed, renamed_proof}),
            "bundle survives transport");
    const auto shadowing = check(decoded_question, decoded_proof);
    require(shadowing.status == Status::accept && shadowing.locals == std::vector<std::size_t>{0},
            "the shadowing proof uses the outside index and its own bound variable");

    const auto alternative = (dir / "existing-local").string();
    record::save(alternative, "horos1 proof\nterm L A @F #0 #1\nend\n");
    const auto restored_local = record::candidate(alternative, decoded_question);
    const auto existing = check(decoded_question, restored_local);
    require(existing.status == Status::accept && existing.locals == std::vector<std::size_t>{0, 1},
            "slot one references the original local premise");
}

void reader_boundaries(const fs::path& dir) {
    const auto D = c("D");
    const Problem q{{{"D", type()}}, {{"x", D}}, arrow(D, D)};
    const auto bad_proof = (dir / "bad-proof").string();
    const auto refuse_text = [&](std::string_view label, const std::string& term) {
        record::save(bad_proof, "horos1 proof\nterm " + term + "\nend\n");
        expect_failure(label, [&] { record::candidate(bad_proof, q); });
    };
    refuse_text("unknown wire tag", "X");
    refuse_text("extra node after a complete term", "L @D #1 @D");
    refuse_text("invalid wire constant name", "@bad/name");
    refuse_text("out-of-range slot", "L @D #2");
    refuse_text("slot is outside its binder body", "L #1 #1");
    refuse_text("slot is missing its index", "#");
    record::save(bad_proof, "horos1 proof\nterm L @D\n");
    expect_failure("incomplete wire record", [&] { record::candidate(bad_proof, q); },
                   Failure::missing);
}

} // namespace

int main(int argc, char** argv) try {
    if (argc != 2) {
        std::cerr << "usage: record-tests TEMP_DIR\n";
        return 2;
    }
    const auto dir = fresh_directory(argv[1]);
    writer_boundaries();
    round_trip(dir);
    reader_boundaries(dir);
    std::cout << "Horos record tests passed\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
