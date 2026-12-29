"""Compare complete Lean modules against a checked source baseline."""
import subprocess

from verify_variants import audit_variant


def select_source(root, module, baseline, variants, group, lean_path):
    def audit(name, text):
        directory = root / name
        directory.mkdir()
        (directory / f"{module}.lean").write_text(text, encoding="utf-8")
        return audit_variant(directory, module, group, lean_path)

    interface, (lines, size), nodes = audit("original", baseline)
    evaluated = [(size, nodes, "original", baseline)]
    report = [f"public_declarations={len(interface)}",
              f"original accepted lines={lines} bytes={size} affected_nodes={nodes}"]
    for name, text in variants.items():
        try:
            actual, (lines, size), nodes = audit(name, text)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
            report.append(f"{name} rejected see {name}/compile.log or {name}/audit.log")
            continue
        if actual != interface:
            report.append(f"{name} rejected changed public types or axiom dependencies")
            continue
        report.append(f"{name} accepted lines={lines} bytes={size} affected_nodes={nodes}")
        evaluated.append((size, nodes, name, text))

    # Only replace the baseline for a strict source saving. Proof size
    # breaks ties between improvements without relaxing the source objective.
    best = min(evaluated, key=lambda arm: (arm[0], arm[2] != "original", arm[1], arm[2]))
    (root / f"{module}.lean").write_text(best[3], encoding="utf-8")
    report.append(f"selected={best[2]} bytes={best[0]} affected_nodes={best[1]}")
    text = "\n".join(report) + "\n"
    (root / "source-comparison.log").write_text(text)
    print(text, end="", flush=True)
