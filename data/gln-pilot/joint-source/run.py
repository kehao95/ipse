"""Select a minimum-byte verified rendering in a finite family of GLN edits."""
import argparse
from dataclasses import dataclass
from difflib import unified_diff
from itertools import islice
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2] / "explore"), str(HERE.parent / "lean-source")]
from joint import JointSearch, Route, Unit
from verify_variants import LEAN, OUTLINE, audit_variant

ENDO = "Results/AllFields/ProperMotives/EndomorphismLifts.lean"
PRISM = "ArtinConjecture/GaloisFields/HomologicalAlgebra/ShapiroLemma/PrismIdentity.lean"
PUSHOUT = "ArtinConjecture/AllFieldsProofs/GammaSpaces/GammaSpaceHomotopyCategory/WeakPushout.lean"
DECL = re.compile(r"(?m)^(?:private )?(?:theorem|lemma|def) (\w+)\b|^end\s+\w")
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta) +)?import +([\w.]+)")
REWRITE = "← Category.assoc, h, Category.assoc"


@dataclass(frozen=True)
class Edit:
    path: str
    start: int
    end: int
    text: str

    @property
    def cost(self):
        return len(self.text.encode("utf-8"))


def declaration(source, name):
    matches = list(DECL.finditer(source))
    for i, match in enumerate(matches):
        if match[1] == name:
            end = matches[i + 1].start() if i + 1 < len(matches) else len(source)
            return match.start(), end
    raise ValueError(f"declaration not found: {name}")


def from_patch(root, name, patch):
    return subprocess.check_output(
        ["patch", "-s", "-o", "-",
         str(root / name), str(HERE.parent / "lean-source" / patch)], text=True, timeout=15)


def prepare(source, inputs):
    slots, variants, material = {}, {}, {}
    units = {"mathlib-reassoc": Unit(0)}
    holders = {}

    def slot(path, name):
        start, end = declaration(inputs[path], name)
        target = f"{Path(path).stem}.{name}"
        slots[target] = Edit(path, start, end, inputs[path][start:end])
        variants[target] = {"original": (Route("original", slots[target].cost), slots[target])}
        return target

    def alternative(target, name, text, dependencies=()):
        old = slots[target]
        replacement = Edit(old.path, old.start, old.end, text)
        variants[target][name] = (Route(name, replacement.cost, dependencies), replacement)

    def add_helper(path, at, rendered, name):
        pos, _ = declaration(inputs[path], at)
        start, end = declaration(rendered, name)
        edit = Edit(path, pos, pos, rendered[start:end])
        material[name] = edit
        units[name] = Unit(edit.cost)

    def extract(text, name):
        start, end = declaration(text, name)
        return text[start:end]

    endo = from_patch(source, ENDO, "EndomorphismLifts.patch")
    add_helper(ENDO, "comp", endo, "lift_postcompose")
    for name in ("comp", "base", "trans"):
        target = slot(ENDO, name)
        alternative(target, "local-helper", extract(endo, name), ("lift_postcompose",))
        holders[target] = slots[target].text

    target = slot(PUSHOUT, "exists_desc_of")
    holders[target] = slots[target].text
    for target, text in holders.items():
        if text.count(REWRITE) != 1:
            raise ValueError(f"expected a single registered rewrite occurrence in {target}")
        alternative(target, "reassoc", text.replace(REWRITE, "reassoc_of% h"), ("mathlib-reassoc",))

    prism = from_patch(source, PRISM, "PrismIdentity.patch")
    add_helper(PRISM, "hP_rec", prism, "alternatingSum_succ")
    # Candidate rendered with the same statement and a short Mathlib simp proof.
    # Full-module replay, rather than this edit, determines admissibility.
    old = material["alternatingSum_succ"]
    compact = """private lemma alternatingSum_succ {n : ℕ} (f : Fin (n + 1) → V) :
    (∑ j, (-1 : ℤ) ^ j.val • f j) = f 0 - ∑ j : Fin n, (-1 : ℤ) ^ j.val • f j.succ := by
  simp [Fin.sum_univ_succ, pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]

"""
    material["alternatingSum_succ"] = Edit(old.path, old.start, old.end, compact)
    units["alternatingSum_succ"] = Unit(material["alternatingSum_succ"].cost)
    add_helper(PRISM, "prism", prism, "dH_cons")
    for name, deps in {
        "hP_rec": ("alternatingSum_succ",),
        "dH_eq_tail_sub_dH_cons": ("alternatingSum_succ",),
        "hP_one": (),
        "prism": ("dH_cons",),
    }.items():
        alternative(slot(PRISM, name), "refactored", extract(prism, name), deps)

    return slots, variants, units, material


def materialize(inputs, edits):
    texts = {}
    for path, text in inputs.items():
        cursor, parts = 0, []
        for edit in sorted((e for e in edits if e.path == path), key=lambda e: (e.start, e.end)):
            if edit.start < cursor:
                raise ValueError(f"overlapping edits in {path}")
            parts.extend([text[cursor:edit.start], edit.text])
            cursor = edit.end
        texts[path] = "".join(parts) + text[cursor:]
    return texts


def source_bytes(inputs):
    return sum(len(s.encode("utf-8")) for s in inputs.values())


def install(root, path, text):
    dst = root / path
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(text, encoding="utf-8")


def verification(source, inputs, output, lean_path):
    deps_root = output / "prerequisites"
    deps_root.mkdir()
    visiting, done, order = set(), set(), []

    def visit(path):
        if path in done or not (source / path).is_file():
            return
        if path in visiting:
            raise ValueError(f"local import cycle: {path}")
        visiting.add(path)
        text = (source / path).read_text(encoding="utf-8")
        for module in IMPORT.findall(text):
            visit(module.replace(".", "/") + ".lean")
        visiting.remove(path)
        done.add(path)
        order.append(path)
        if path in inputs:
            return
        install(deps_root, path, text)
        env = {**os.environ, "LEAN_PATH": f"{deps_root}:{lean_path}"}
        command = [*LEAN, "-o", str(Path(path).with_suffix(".olean")), path]
        p = subprocess.run(command, cwd=deps_root, env=env, capture_output=True, text=True, timeout=90)
        (deps_root / path).with_suffix(".log").write_text(p.stdout + p.stderr)
        if p.returncode:
            raise RuntimeError(f"cannot compile prerequisite {path}:\n{p.stdout}{p.stderr}")

    for path in inputs:
        visit(path)
    return make_auditor(inputs, output, deps_root, order, lean_path)


def make_auditor(inputs, output, deps_root, order, lean_path):
    def audit(label, texts):
        root = output / label
        # Lean resolves a module prefix through the first matching root.
        # Keep the unchanged transitive inputs alongside the edited modules.
        shutil.copytree(deps_root, root, copy_function=os.link)
        data = {}
        for path in order:
            if path in texts:
                text = texts[path]
                if IMPORT.findall(text) != IMPORT.findall(inputs[path]):
                    raise ValueError(f"{path}: this pilot uses the same imports in every route")
                install(root, path, text)
                module = path.removesuffix(".lean").replace("/", ".")
                group = OUTLINE.get(Path(path).stem, ["exists_desc_of"])
                data[path] = audit_variant(root, module, group, f"{deps_root}:{lean_path}",
                                           strict=(path != PRISM))
        return data

    return audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gln", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--states", type=int, default=10000)
    parser.add_argument("--verify-limit", type=int, default=6)
    args = parser.parse_args()
    root, out = args.gln.resolve(), args.output.resolve()
    out.mkdir()
    inputs = {p: (root / p).read_text(encoding="utf-8") for p in (ENDO, PRISM, PUSHOUT)}
    slots, variants, units, material = prepare(root, inputs)
    unchanged = source_bytes(inputs) - sum(edit.cost for edit in slots.values())
    baseline_units = tuple(name for name in units if name not in material)
    if args.verify_limit < 0:
        parser.error("--verify-limit must be nonnegative")
    goals = [[r for r, _ in variants[name].values()] for name in slots]
    independent = [next(iter(JointSearch([routes], units, paid=baseline_units))) for routes in goals]
    independent_units = frozenset().union(*(choice.units for choice in independent))
    independent_names = tuple(choice.routes[0] for choice in independent)

    def render(routes, used):
        edits = [variants[goal][route][1] for goal, route in zip(slots, routes)]
        edits.extend(material[u] for u in sorted(used) if u in material)
        return materialize(inputs, edits)

    independent_text = render(independent_names, independent_units)
    search = JointSearch(goals, units, paid=baseline_units, limit=args.states,
                         below=source_bytes(inputs) - unchanged)
    audit = verification(root, inputs, out, os.environ["GLN_LEAN_PATH"])
    before = audit("original", inputs)

    def matching(after):
        return all(after[p][0] == before[p][0] for p in inputs)

    try:
        independent_checked = matching(audit("independent", independent_text))
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        independent_checked = False

    selected, stats, text, attempts = None, before, inputs, []
    for i, plan in enumerate(islice(search, args.verify_limit), 1):
        proposal = render(plan.routes, plan.units)
        size = source_bytes(proposal)
        if size != unchanged + plan.cost:
            raise RuntimeError("materialized source does not match the priced plan")
        record = {
            "routes": dict(zip(slots, plan.routes)),
            "requires": {goal: list(variants[goal][route][0].requires)
                         for goal, route in zip(slots, plan.routes)},
            "units": {u: units[u].cost for u in sorted(plan.units)},
            "bytes": size,
        }
        attempts.append(record)
        try:
            result = audit(f"plan-{i}", proposal)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
            record.update(status="rejected", reason=str(error))
        else:
            if matching(result):
                record["status"] = "accepted"
                selected, stats, text = record, result, proposal
                break
            record.update(status="rejected", reason="changed public interface")

    patch = "".join("".join(unified_diff(inputs[p].splitlines(keepends=True),
                                          text[p].splitlines(keepends=True), "a/" + p, "b/" + p))
                    for p in inputs).replace("\n \n", "\n\n")
    (out / "selected.patch").write_text(patch, encoding="utf-8")
    summary = {
        "verdict": "shorter checked joint plan" if selected else "original",
        "selected": selected,
        "original_bytes": source_bytes(inputs), "selected_bytes": source_bytes(text),
        "independent_selection": {
            "bytes": source_bytes(independent_text),
            "same_types_and_axioms": independent_checked,
            "routes": dict(zip(slots, independent_names)),
        },
        "states": search.visited, "remaining_lower_bound": (
            unchanged + search.remaining_lower_bound if search.remaining_lower_bound is not None else None),
        "attempts": attempts,
        "modules": {p: {"public_declarations": len(before[p][0]),
                         "original_lines_bytes_nodes": [*before[p][1], before[p][2]],
                         "selected_lines_bytes_nodes": [*stats[p][1], stats[p][2]]} for p in inputs},
    }
    encoded = json.dumps(summary, indent=2) + "\n"
    (out / "summary.json").write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
