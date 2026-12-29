# gln 定理源码大小索引

`proofs.sqlite3` 按上游提交 `9924a353b78b2920c20fdf585ae0e302d6206451` 的跟踪源码建立。它将定理名、文件路径、声明范围、证明体大小和项目内直接依赖数放到同一个可筛选索引。原有的 [comparator 清单](INDEX.md) 仍用来区分高层入口和其他验收目标。

## 概况

- 扫描 129,497 份 Lean 文件。解答侧定位到 1,199,106 条有名定理和引理，其中 1,188,040 条识别出证明体大小。
- 29 条高层入口全部可查，排名第一的 `Results.section_conjecture_theorem` 是 20 行证明。这些入口往往是现有结论的组装。
- `Results/` 中较长的内部证明可超过 200 行。初次试验可优先挑 10–60 行且项目内直接依赖数为 0 的模块。

| 快照 | 内容 |
| --- | --- |
| [shortlist.tsv](shortlist.tsv) | 40 个适合先看的内部定理，10–60 行证明且项目内直接依赖数为 0 |
| [high-level-sizes.tsv](high-level-sizes.tsv) | 29 条高层入口及其源码大小 |
| [top-results.tsv](top-results.tsv) | `Results/` 中按证明行数排名的前 100 条 |
| [results-module-sizes.tsv](results-module-sizes.tsv) | `Results/` 中总证明行数较多的 40 个模块 |
| [top-solutions.tsv](top-solutions.tsv) | 全解答侧按证明行数排名的前 100 条 |
| [statistics.tsv](statistics.tsv) | 仓库版本与统计摘要 |

## 从 Ipse 仓库根目录查询

```sh
index=data/gln-pilot/index
db="$index/proofs.sqlite3"
python3 "$index/proof_index.py" stats "$db"
python3 "$index/proof_index.py" find "$db" --exact pairs_cons
python3 "$index/proof_index.py" top "$db" --high-level --limit 29
python3 "$index/proof_index.py" top "$db" --module Results/ --by chars --limit 20
python3 "$index/proof_index.py" top "$db" --module Results/ --max-local-imports 0 --min-lines 10 --max-lines 60
python3 "$index/proof_index.py" modules "$db" --module Results/ --max-local-imports 0 --limit 15
```

`proof_lines` 是识别到的证明体所占的非空源码行数，排除注释。同行的 `:= by` 起始行计入。`declaration_lines` 则包括定理陈述。`proof_chars` 是去掉注释、字符串内容和空白后的字符数，方便识别很长的单行证明。这些是**源码筛选指标**。编译后的证明项体积、构建耗时和传递公理依赖需要分别查验。

默认查询排除 `Challenge.lean`，允许用 `--challenge` 一并查看。显式 `sorry` 或 `admit` 有标记，缺少该标记不能代替 Lean 核验。范围由源码扫描确定。遇到无法安全拆分的 `where`、等式分支等形式，证明体大小留空。命名空间是源码层的定位线索，文件与行号用于核对原文。Lean 生成的辅助声明不在此表。

重建时指定一个新文件名，例如 `python3 "$index/proof_index.py" build data/gln /tmp/gln-proofs.sqlite3`。完整数据库是本地生成物，查询脚本和以下快照可以独立共享。
