# 单条原始 Lean 证明压缩

`SingleProof.lean` 从编译后的上游 `MultisetPairs.lean` 读取 `SectionsAndComplements.Close.Gu.Order.pairs_cons` 的完整内核证明项。它保持原声明类型，在原有外层参数内把重复的有类型子项提取为局部 `let`。每一步都把新定义代回，按表达式结构核对能否恢复前一步。原证、压缩结果和重新加载的两份 JSON 均交给 Lean 内核检查。

| 模式 | 表达式树节点 | 类型及证明 JSON 字节 |
| --- | ---: | ---: |
| 原证明 | 22,026 | 300,065 |
| 只共享证明类型的子项 | 22,023 | 299,825 |
| 共享证明里的所有重复子项 | 3,060 | 36,863 |

表中的体积来自 Ipse 的 `Portable` 树形序列化。Lean 自有堆表示、编译产物体积及重放耗时需单独计量。高缩幅主要来自重复的数据表达式和隐式参数。提取的是这条证明内部的共享定义。跨参数泛化不在本次试跑范围内。

## 复现

在公开 Ipse 仓库根目录运行，使用 gln 指定的 Lean 和 Mathlib 版本。

```sh
work=$(mktemp -d)
(
  cd data/gln
  lake exe cache get Mathlib.Data.Multiset.Bind Mathlib.Data.Multiset.UnionInter
  lake env printenv LEAN_PATH > "$work/lean-path"
)
cp data/gln/Results/AllFields/MackeyObstruction/MultisetPairs.lean "$work/"
cp bootstrap/Portable.lean "$work/"
cp data/gln-pilot/single-proof/SingleProof.lean "$work/"
(
  cd "$work"
  export LEAN_PATH="$(cat lean-path):$PWD"
  lean +leanprover/lean4:v4.34.1 -DwarningAsError=true -o MultisetPairs.olean MultisetPairs.lean
  lean +leanprover/lean4:v4.34.1 -DwarningAsError=true -o Portable.olean Portable.lean
  lean +leanprover/lean4:v4.34.1 -DwarningAsError=true SingleProof.lean
  IPSE_PROOFS_ONLY=1 lean +leanprover/lean4:v4.34.1 -DwarningAsError=true SingleProof.lean
)
```
