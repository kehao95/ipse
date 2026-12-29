# Ipse

[中文介绍](README.zh-CN.md) · [Roadmap](ROADMAP.md) · [Kernel](core/kernel.cpp) · [Proof networks](bootstrap/NETWORK.md) · [Contributing](CONTRIBUTING.md)

**Can a proof help solve a later problem even when its conclusion is useless there?**

Ipse is a research project on finding and reusing intermediate lemmas. It records the steps of a derivation, turns the local assumptions that a step uses into explicit parameters, and tries the resulting construction on a new goal. A new application has to pass the checker in its own context.

Our central design goal is [joint proof discovery](theory/JOINT.md). Given several open problems, their permitted assumptions and a shared budget, can incomplete derivations together reveal a new mathematical object or lemma? The desired result is a shared network with an independently checkable proof for each solved problem and explicit obligations for the rest. The [live workspace](live/README.md) already shares intermediate results and checks local exclusions. Discovering shared objects and choosing proofs for the whole set remain research goals.

For example, a proof about enlarging a collection of rules contains a useful induction step. Ipse can extract that step, drop an unused assumption, and apply it **twice** with different arguments in a later proof. See [the two theorems](theory/Discovery.lean) and [the experiment](bootstrap/README.md).

## Quick start

Use a C++20 compiler and a POSIX shell. The standalone checker uses the C++ standard library. For the [live workspace and proof distillation](live/README.md), build with SQLite 3 headers and library available. The [local computation model](theory/LOCAL.md) describes the theory. The test suite also uses `awk`, `sed`, and `shasum`. Run these commands from the repository root.

```sh
sh test.sh
sh build.sh build
build/network examples/network.ipse
```

The sample network has three closed slices and one open question. The network reader checks the structure of the selected proof trees. The rules and their application to a concrete mathematical problem still need verification.

### Pass a lemma to a second problem

The first problem concerns two strings that a predictor cannot distinguish. The second asks how accurately a real number can be recovered from its square. Both use a distance bound. In this example the proofs are supplied, so you can inspect exactly what the second problem inherits.

```sh
build/examples build/inputs
a=build/inputs/observation-bits
b=build/inputs/observation-square
build/ipse check "$a.question" "$a.proof" --save build/first
build/ipse export "$a.question" build/first IpseGap build/gap
build/ipse check "$b.question" "$b.proof" --use build/gap --save build/second
build/ipse replay "$b.question" build/second
```

The recipient checks the lemma against its own allowed declarations. Try omitting `--use build/gap` from the second check. It should reject the missing definition. The exit codes for the checker are 0 for acceptance, 1 for rejection and 2 for an interrupted check.

To investigate discovery, run `sh explore/residual/run.sh`. It includes [proof extraction](explore/README.md) and [nine problems about changing premises](explore/residual/README.md). These experiments use limited search methods and fixed public examples.

## Rebuild Lean proofs

The optional Lean experiment uses Lean and Mathlib 4.36.0. With [elan](https://github.com/leanprover/elan) installed, prepare the packages and run the checks.

```sh
lake exe cache get
sh theory/check.sh
sh bootstrap/run.sh > build-bootstrap.log
head -n 1 build-bootstrap.log
```

The bootstrap works on temporary copies. It withholds 14 proof bodies, reconstructs 12 with proof search and two with a separate witness search, then replays the results without either native search program. Lean still rebuilds the candidate graph and checks the proofs. To compare which earlier proofs help with later questions, keep the directory printed on the first line.

```sh
work=$(sed -n '1s/^work=//p' build-bootstrap.log)
sh examples/lean/run.sh "$work"
sh bootstrap/transfer.sh "$work"
sh bootstrap/grow.sh "$work" "$work/evidence/network.ipse" bootstrap/cases/A.lean
```

The [Lean round trip](examples/lean/run.sh) takes a proof from `Offers.mono`, extracts its subproofs and attempts `shortcut` without importing either theorem. It writes `clean/Delivered.lean` in a new temporary directory, compiles it with only the mathematical basis, and checks the result against the original target.

On three small provable transfer questions, the search solved one with only whole theorems and all three when intermediate constructions were available. A fourth question remained unresolved. Lean separately checks a [counterexample](bootstrap/cases/Counterexample.lean). These are now public regression cases. They do not establish a general improvement under equal time budgets.

## What is checked?

- The [native kernel](core/kernel.hpp) checks explicit terms in a small dependent function calculus. It tracks which assumptions the proof uses. It does not establish consistency of the supplied theory.
- The [search code](explore/) proposes constructions. Search failure leaves a question open.
- The [Lean bridge](bootstrap/Bridge.lean) rebuilds concrete proofs and submits them to Lean. The current interchange format supports closed, monomorphic terms. Run only trusted Lean source and build scripts.

[Kernel specification](SPEC.md), [mathematical foundations](FOUNDATIONS.md), [research philosophy](PHILOSOPHY.md) and [theory guide](theory/README.md) are available in Chinese. Ipse is an experimental implementation. Its file formats may change.

## License

Ipse uses the [MIT + No Capture License (MITNC-1.1)](LICENSE). This is a source-available license. Section 2 defines which parties are excluded.
