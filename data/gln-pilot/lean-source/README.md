# gln 的 Lean 源码简并候选

上游基线为 `9924a353b78b2920c20fdf585ae0e302d6206451`。三个补丁各自独立。全部使用 gln 锁定的 Lean 4.34.1 与 Mathlib 编译原文件和候选文件。逐一比较 39 条原有公开声明的类型与传递公理依赖。以下证明项节点数统计各组改动过的证明和新增私有引理。

| 候选 | 可在源码中看到的复用 | 文件行数 | 所涉证明项树节点 |
| --- | --- | ---: | ---: |
| [PrismIdentity](PrismIdentity.patch) | 交替和的首项递推由 `hP_rec` 和 `dH_eq_tail_sub_dH_cons` 共用。对 `Fin.cons` 的微分公式在主证明重复调用，零维同伦从已有两条结论推出 | 125 → 122 | 594,849 → 379,789 |
| [EndomorphismLifts](EndomorphismLifts.patch) | `comp`、`base`、`trans` 共用 `lift_postcompose` | 62 → 66 | 8,653 → 5,778 |
| [PerfectPairings](PerfectPairings.patch) | `left` 通过基变换与交换两个参数可交换，从 `right` 推出，合并两处张量积归纳 | 112 → 113 | 656,936 → 385,493 |

`PrismIdentity` 的 Lean 源码从 5,755 字节降到 5,426 字节。它是这三组中整体源文件也缩短的一组。该文件原本已有弃用警告，候选保留这些原有行。

`EndomorphismLifts` 是本轮使用 Ipse 的往返样本。脚本读取 `base` 与 `trans` 的原始 `rw` 片段，以手写的透明映射将复合、等式与重写规则导入原生关系。Ipse 生成候选并重放两个实例，然后在从未给出答案的第三个原生片段 `comp` 中用该引理求得答案。`native.log` 中的 `via=law` 和答案依赖边记录了复用。完整引理的证明项由脚本转回 Lean，用原文件的对象、类型以及复合重新检查。另两组由人工提炼并用 Lean 验证。

## 让证明简并服务源码精简

`cat_fragment.py --compare-source` 从已核验的 Ipse 等式证明读取合成、对称和逐步改写。它尝试显式证明项、短 `rw` 辅助引理，以及适用时由 Mathlib 现有的 `reassoc_of%` 直接表达右复合。最后一种直接改写原文中匹配的三处证明，不添加辅助声明或 import。这个适配器当前只覆盖范畴复合的等式片段。

| 完整文件 | 源码字节 | 所涉证明项树节点 |
| --- | ---: | ---: |
| 原文 | 2,461 | 8,653 |
| 显式项辅助引理 | 2,629 | 5,778 |
| 短 `rw` 辅助引理 | 2,571 | 7,138 |
| [直接复用 Mathlib](EndomorphismLifts.source.patch) | 2,389 | 8,971 |

四份完整文件都由 Lean 4.34.1 核验，7 条公开声明的类型与传递公理依赖保持一致。源码目标选 2,389 字节的方案，证明项最小的方案仍保留为另一份候选。比较器只在整个文件严格缩短时替换原文。

## 复现

将补丁应用于已固定上游版本的临时副本。原始和修改后的三个 Lean 文件分别放进同一工作目录下的 `before/`、`after/`。把本目录的 Python 脚本复制到它们的父目录。

- `IPSE_BIN=/path/to/bin python3 cat_fragment.py` 在最新的原生二进制中复做两份片段及第三份的复用，更新 `after/EndomorphismLifts.lean` 中候选引理的证明体。
- 同时设置 `IPSE_BIN` 和 `GLN_LEAN_PATH`，运行 `python3 cat_fragment.py --compare-source`。它将每个完整候选、Lean 回执、`source-comparison.log` 和选中的 `EndomorphismLifts.lean` 保存到打印的 `native-*` 目录。原有 `before/` 和 `after/` 文件仍可用于原先的对照。
- `GLN_LEAN_PATH=/path/to/portable:/path/to/mathlib/build/lib/lean:… python3 verify_variants.py` 用上游锁定的编译缓存复核类型、公理和体积。路径须包含已编译的 `bootstrap/Portable.lean` 与 Mathlib 依赖的 Lean 模块。
- 同一环境下可运行 `python3 test_source_variants.py`，检查坏证明、变更类型或公理、增加公开声明，以及没有源码收益时的回退。

补丁中来自上游的材料继续遵循 [Apache 2.0](../LICENSE.gln)。
