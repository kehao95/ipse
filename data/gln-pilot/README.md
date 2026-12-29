# gln 简并试跑

上游版本为 `9924a353b78b2920c20fdf585ae0e302d6206451`。`comparator.json` 列出 3,858 个目标，其中 29 个以 `Results.` 开头。仓库有 129,497 个跟踪的 Lean 文件。去掉 `Challenge.lean` 后，源码扫描识别出约 119.9 万个 `theorem` 或 `lemma` 声明。`Challenge.lean` 含 `sorry` 占位。上述是清单与源码计数，整个解答库的公理闭包仍有待核对。

## 两个高层证明片段

`Results/Main.lean` 里的 `ramanujan_selberg` 与 `riemann_hypothesis_standard_and_pairs` 都先从同一个 `models` 构造中取出指定数域上的结论包，再取不同投影。

`distill_slices.py` 按两段实际源表达式制作有类型的输入，略去数域类型类等领域细节，以命题变量保留投影和应用的结构。Ipse 自动找到四条公共引理，完整的按数域取出结论包那条存于 `model-law/`。两份代回证明由 Ipse 重放。脚本把这条引理和代回项转回 `Replay.lean`，由 Lean 4.34.1 在抽象环境下核验。原始的两条高层定理尚未完整重建。

从公开 Ipse 仓库根目录复现。

```sh
work=$(mktemp -d)
sh build.sh "$work/bin" --live
python3 data/gln-pilot/distill_slices.py data/gln "$work/bin" "$work/replay"
lean +leanprover/lean4:v4.34.1 -DwarningAsError=true "$work/replay/Replay.lean"
(cd data/gln && python3 ../gln-pilot/count_lean.py)
```

给上面的 `distill_slices.py` 加 `--directed` 可另开两个空白工作区，只给各自的类型化题面，检验 Ipse 能否从目标反推到共同的 `Data`。脚本保存请求轨迹，将新找到的证明独立重放，并在 `Replay.lean` 中把证明项还原为实际的 Lean 合取投影。这项回归只覆盖从原定理抽出的投影链。

## 原始 Lean 证明读取

使用上游指定的 Lean 与 Mathlib 版本编译 `Results/AllFields/Covers/Continuity.lean`。`continuous_conj` 与 `continuous_scalar` 的原始内核项均经 Ipse 的 `Portable.certify` 检查并序列化。它们只依赖 `propext`、`Classical.choice`、`Quot.sound`。见 `Inspect.lean` 和导出的 JSON。现有 `distill` 只接收原生证明包，Lean 内核项的直接简并仍需桥接。
