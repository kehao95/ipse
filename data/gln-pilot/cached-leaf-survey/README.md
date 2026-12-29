# 只导入 Mathlib 的四个 Lean 模块

以 gln `9924a353b78b2920c20fdf585ae0e302d6206451` 为基准。四个候选模块没有项目内直接导入，共有 61 个原有公开声明。使用 gln 锁定的 Lean 4.34.1 和 Mathlib 复编修改前后的完整模块，比较公开声明的类型和传递公理依赖。

| 模块 | 改动 | 源码字节 | 所测证明树节点 |
| --- | --- | ---: | ---: |
| [InducedCosetCombinatorics](InducedCosetCombinatorics.patch) | 直接使用唯一存在性给出的见证，省去拆出再重装 | 3,677 → 3,561 | 8,089 → 4,563 |
| [IntermediateFields](IntermediateFields.patch) | 把连续性证明沿子类型嵌入复用 | 6,035 → 5,968 | 463,047 → 406,993 |
| [ClassFunctionMeans](ClassFunctionMeans.patch) | 用局部积分定义代替存在量词见证与函数等式转运 | 7,392 → 7,352 | 142,646 → 135,639 |
| [ConicRing](ConicRing.patch) | 用消去律和乘法重排替换三个 `ring` 调用 | 3,981 → 4,043 | 2,349,940 → 1,036,502 |

节点数为相应声明组的 Lean 表达式树大小，计入组中新增私有引理。三处同时压缩源码和证明树，`ConicRing` 选择以多 62 字节源码换取约 56% 的树节点缩减。候选由人工提出，Lean 复编与公共接口对照脚本负责核验。

四个补丁按表中顺序各自提交到本地积累分支，提交为 `25740e1bd`、`c5fc2e0f8`、`1e568e8ad` 与 `d58791b76`。

陪集代表还有一版共享完整的存在唯一性关系，源码与证明树都增大。共轭等价的一版缩小了证明树，同时新增了自动生成的公开 `Extends.conj.congr_simp`，因此保留接口完全一致的版本。全部候选读数见 [metrics.json](metrics.json)。

用 `GLN_LEAN_PATH` 指向固定的 Mathlib 依赖和已编译的 Ipse `Portable.olean`，运行 `python3 verify.py GLN_CHECKOUT` 可重放选中的四个补丁。陪集代表原文件已有弃用与未使用 simp 参数提示，对其前后版本均允许相同警告。下游与全量构建尚未复跑。见 [verified.log](verified.log)。

补丁中的上游材料继续遵循 [Apache 2.0](../LICENSE.gln)。
