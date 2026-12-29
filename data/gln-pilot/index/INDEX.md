# gln 证明索引

按定理查询源码大小、按依赖筛选候选，请见[证明大小索引](PROOF_SIZES.md)。

上游提交 `9924a353b78b2920c20fdf585ae0e302d6206451`，Lean 工具链 `leanprover/lean4:v4.34.1`。

- [targets.tsv](targets.tsv) 收录全部 3,858 个 comparator 目标。其中 29 个是高层成果入口，以下列出源码位置。其余行保留准确的 Lean 声明名，包含自动生成名，未定位的源码字段以 `-` 表示。
- [results-modules.tsv](results-modules.tsv) 收录 1,742 个 `Results/` 模块及其直接依赖数。由此可找项目内零依赖的模块。外部依赖仍可能需要 Mathlib 缓存。
- `Challenge.lean` 含占位。索引记录入口及源码位置，证明状态需要以原工具链复核。

## 单文件候选

- [MultisetPairs.lean](../../gln/Results/AllFields/MackeyObstruction/MultisetPairs.lean) 的 `SectionsAndComplements.Close.Gu.Order.pairs_cons`，已从原证明实跑单条压缩。
- [Continuity.lean](../../gln/Results/AllFields/Covers/Continuity.lean) 的 `continuous_conj`、`continuous_scalar`，已有原始内核项导出。

## 高层成果入口

| Lean 声明 | 源码 |
| --- | --- |
| `Results.words` | [Results/Main.lean:111](../../gln/Results/Main.lean#L111) |
| `Results.cusp_forms_are_covers` | [Results/Main.lean:122](../../gln/Results/Main.lean#L122) |
| `Results.ramanujan_selberg` | [Results/Main.lean:127](../../gln/Results/Main.lean#L127) |
| `Results.riemann_hypothesis_standard_and_pairs` | [Results/Main.lean:132](../../gln/Results/Main.lean#L132) |
| `Results.base_change_induction_strong_artin` | [Results/Main.lean:139](../../gln/Results/Main.lean#L139) |
| `Results.purity_and_riemann_hypothesis` | [Results/Main.lean:146](../../gln/Results/Main.lean#L146) |
| `Results.eigenvalue_one_quarter_implies_artin` | [Results/Main.lean:152](../../gln/Results/Main.lean#L152) |
| `Results.cusp_forms_equiv_irreducible_representations` | [Results/Main.lean:157](../../gln/Results/Main.lean#L157) |
| `Results.functoriality_all_representations` | [Results/Main.lean:170](../../gln/Results/Main.lean#L170) |
| `Results.galois_to_automorphic` | [Results/Main.lean:174](../../gln/Results/Main.lean#L174) |
| `Results.riemann_hypothesis_automorphic_and_sato_tate` | [Results/Main.lean:178](../../gln/Results/Main.lean#L178) |
| `Results.automorphic_to_galois` | [Results/Main.lean:190](../../gln/Results/Main.lean#L190) |
| `Results.arithmetic_representations_de_rham` | [Results/Main.lean:198](../../gln/Results/Main.lean#L198) |
| `Results.weight_monodromy_theorem` | [Results/Main.lean:203](../../gln/Results/Main.lean#L203) |
| `Results.artin_type_implies_artin` | [Results/Main.lean:208](../../gln/Results/Main.lean#L208) |
| `Results.weights_zero_one_iff_abelian_varieties` | [Results/Main.lean:211](../../gln/Results/Main.lean#L211) |
| `Results.hasse_weil_smooth_proper` | [Results/Main.lean:223](../../gln/Results/Main.lean#L223) |
| `Results.section_conjecture_theorem` | [Results/Main.lean:234](../../gln/Results/Main.lean#L234) |
| `Results.p_curvature_theorem` | [Results/Main.lean:280](../../gln/Results/Main.lean#L280) |
| `Results.ramanujan` | [Results/Main.lean:288](../../gln/Results/Main.lean#L288) |
| `Results.riemannForMotives` | [Results/Main.lean:289](../../gln/Results/Main.lean#L289) |
| `Results.automorphyOfMotives` | [Results/Main.lean:290](../../gln/Results/Main.lean#L290) |
| `Results.grandRiemann` | [Results/Main.lean:291](../../gln/Results/Main.lean#L291) |
| `Results.eigenvalueOneQuarter` | [Results/Main.lean:292](../../gln/Results/Main.lean#L292) |
| `Results.points_are_zeros_definition` | [Results/Definitions.lean:59](../../gln/Results/Definitions.lean#L59) |
| `Results.shtukas_definition` | [Results/Definitions.lean:62](../../gln/Results/Definitions.lean#L62) |
| `Results.periodRings` | [Results/Definitions.lean:65](../../gln/Results/Definitions.lean#L65) |
| `Results.arthurForm` | [Results/Beyond.lean:9](../../gln/Results/Beyond.lean#L9) |
| `Results.genericTempered` | [Results/Beyond.lean:15](../../gln/Results/Beyond.lean#L15) |

## 按目录统计 Lean 文件

| 目录或文件 | 数量 |
| --- | ---: |
| `AbcConjecture` | 5,183 |
| `AbelianVarieties` | 2,470 |
| `AlgebraicGeometry` | 2,747 |
| `AnabelianGeometry` | 42,847 |
| `ArtinConjecture` | 24,666 |
| `AutomorphicForms` | 7,839 |
| `Challenge.lean` | 1 |
| `ForMathlib` | 767 |
| `Functoriality` | 6,318 |
| `GaussianModel` | 26,908 |
| `Motives` | 1,235 |
| `PCurvature` | 659 |
| `PadicHodgeTheory` | 160 |
| `Reciprocity` | 5,016 |
| `Results` | 1,742 |
| `ZilberPink` | 939 |
