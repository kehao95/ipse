"""Generate a small source index for gln without loading Mathlib."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("gln", type=Path)
parser.add_argument("out", type=Path)
args = parser.parse_args()
root = args.gln.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)

def git(*args: str) -> str:
    return subprocess.check_output(["git", "-C", root, *args], text=True)

config = json.loads((root / "comparator.json").read_text())
targets = config["theorem_names"]
files = git("ls-files", "-z", "--", "*.lean").split("\0")[:-1]
result_files = [path for path in files if path.startswith("Results/")]
commit = git("rev-parse", "HEAD").strip()
toolchain = (root / "lean-toolchain").read_text().strip()
# Resolve public Results declarations where the umbrella solution actually
# imports the declaring file. A short-name coincidence elsewhere is not used.
umbrella = Path(*config["solution_module"].split(".")).with_suffix(".lean")
imports = re.findall(r"^import\s+(Results\.\S+)", (root / umbrella).read_text(), re.M)
source_files = [Path(*name.split(".")).with_suffix(".lean") for name in imports]
wanted = {name for name in targets if name.startswith("Results.")}
locations: dict[str, list[tuple[str, int]]] = defaultdict(list)
declaration = re.compile(r"^\s*(?:theorem|lemma|def|abbrev)\s+([^\s:(\[{]+)")
for path in source_files:
    in_results = False
    for line_no, line in enumerate((root / path).read_text().splitlines(), 1):
        if line.strip() == "namespace Results":
            in_results = True
        elif line.strip() == "end Results":
            in_results = False
        match = declaration.match(line)
        if in_results and match:
            name = f"Results.{match[1]}"
            if name in wanted:
                locations[name].append((path.as_posix(), line_no))

with (out / "targets.tsv").open("w", newline="") as file:
    rows = csv.writer(file, delimiter="\t", lineterminator="\n")
    rows.writerow(["name", "kind", "file", "line"])
    for name in targets:
        location = locations.get(name, [])
        path, line = location[0] if len(location) == 1 else ("-", "-")
        kind = "high-level" if name.startswith("Results.") else "comparator"
        rows.writerow([name, kind, path, line])

with (out / "results-modules.tsv").open("w", newline="") as file:
    rows = csv.writer(file, delimiter="\t", lineterminator="\n")
    rows.writerow(["module", "file", "local_imports", "external_imports"])
    tracked = {path[:-5].replace("/", ".") for path in files}
    for path in result_files:
        deps = re.findall(r"^\s*import\s+(\S+)", (root / path).read_text(), re.M)
        local = sum(dep in tracked for dep in deps)
        rows.writerow([path[:-5].replace("/", "."), path, local, len(deps) - local])

groups = Counter(path.split("/", 1)[0] for path in files)
header = [
    "# gln 证明索引", "",
    f"上游提交 `{commit}`，Lean 工具链 `{toolchain}`。", "",
    f"- [targets.tsv](targets.tsv) 收录全部 {len(targets):,} 个 comparator 目标。"
    f"其中 {len(wanted)} 个是高层成果入口，以下列出源码位置。"
    "其余行保留准确的 Lean 声明名，包含自动生成名，未定位的源码字段以 `-` 表示。",
    f"- [results-modules.tsv](results-modules.tsv) 收录 {len(result_files):,} 个 `Results/` 模块"
    "及其直接依赖数。由此可找项目内零依赖的模块。外部依赖仍可能需要 Mathlib 缓存。",
    "- `Challenge.lean` 含占位。索引记录入口及源码位置，证明状态需要以原工具链复核。", "",
    "## 单文件候选", "",
    "- [MultisetPairs.lean](../../gln/Results/AllFields/MackeyObstruction/MultisetPairs.lean)"
    " 的 `SectionsAndComplements.Close.Gu.Order.pairs_cons`，已从原证明实跑单条压缩。",
    "- [Continuity.lean](../../gln/Results/AllFields/Covers/Continuity.lean)"
    " 的 `continuous_conj`、`continuous_scalar`，已有原始内核项导出。", "",
    "## 高层成果入口", "",
    "| Lean 声明 | 源码 |", "| --- | --- |",
]
for name in targets:
    if name not in wanted:
        continue
    location = locations.get(name, [])
    if len(location) == 1:
        path, line = location[0]
        cell = f"[{path}:{line}](../../gln/{path}#L{line})"
    else:
        cell = "待定位"
    header.append(f"| `{name}` | {cell} |")
with (out / "INDEX.md").open("w") as file:
    file.write("\n".join(header))
    file.write("\n\n## 按目录统计 Lean 文件\n\n| 目录或文件 | 数量 |\n| --- | ---: |\n")
    for name, count in sorted(groups.items()):
        file.write(f"| `{name}` | {count:,} |\n")
print(f"targets={len(targets)} high_level={len(wanted)} "
      f"located={sum(len(v) == 1 for v in locations.values())} results_modules={len(result_files)}")
