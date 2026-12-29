# 固定定理的 Lean 输出预算试验

固定 `SectionsAndComplements.Close.Gr.Lin.finrank_blocks`。上游基线是 gln 的 `9924a353b`，前一版已简并的 Lean 源码来自积累分支 `55b77c348`。

候选由有限的 Lean 模板组合而成。第一轮尝试成员关系证明和等价构造的 24 种组合，第二轮根据第一轮结果增加了 12 种带显式绑定的变体。每个候选单独交给锁定的 Lean 4.34.1 与 Mathlib，单候选超时 25 秒。通过的候选须与上游目标陈述和传递公理依赖一致。节点数包含私有引理 `mem_eig_blocks`。源码字节数统计整份文件。

| 累计候选 | 通过 | 最小证明树节点 | 对应源码字节 |
| --- | ---: | ---: | ---: |
| 1 | 1 | 118,864 | 5,955 |
| 4 | 4 | 53,677 | 5,867 |
| 12 | 8 | 53,273 | 5,826 |
| 24 | 15 | 52,807 | 5,997 |
| 36 | 27 | 52,058 | 6,058 |

[第一轮原始结果](initial.tsv) · [第二轮原始结果](extended.tsv)。两表各有一行原始上游对照，候选预算不计对照。可见主要改善来自把手写双向映射换成 Mathlib 的 `Equiv.piCurry`、`subtypeEquiv` 和 `subtypePiEquivPi`。这之后的较小证明树需要更多源码。积累分支选择 53,273 节点、5,826 字节的版本。相对前一版少 2 行、树节点少约 55%。原始上游文件为 79 行、5,731 字节、344,899 个节点。选中的版本为 84 行。上游源码仍较短。

[复核日志](verified.log) 的二次独立编译使用未导入测量工具的完整原文件，核对了 12 条原有公开声明的类型和公理依赖。下游构建和全量 comparator 尚未跑。候选枚举与评分由脚本自动完成，模板由人工给定。

## 复现

用上游锁定的 Lean 与 Mathlib，设置 `LEAN_PATH` 使其能导入 Mathlib 和已编译的 `bootstrap/Portable.lean`。从 gln fork 取出两版原始文件。例如在 Ipse 仓库根目录执行：

```sh
trial=data/gln-pilot/eigenspaces-budget
work=$(mktemp -d)
file=Results/AllFields/WeilFormLifts/Eigenspaces.lean
git -C data/gln-fork show "55b77c348:$file" > "$work/reference.lean"
git -C data/gln-fork show "9924a353b:$file" > "$work/upstream.lean"
python3 "$trial/sweep.py" "$work/reference.lean" "$work/upstream.lean" "$work/first" --budget 24
python3 "$trial/sweep.py" "$work/reference.lean" "$work/upstream.lean" "$work/second" --family extended --budget 12
```

补丁中的上游材料继续遵循 [Apache 2.0](../LICENSE.gln)。
