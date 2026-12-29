# 用新版 Ipse 复跑 gln 的既有简并题

工具取 Ipse `60452f23cf64bd1e47967b29720c044dafd3207b`。Lean 使用 gln 固定的 4.34.1 和 Mathlib。题目来自 gln 上游 `9924a353b78b2920c20fdf585ae0e302d6206451`。覆盖上轮 11 个积累模块和独立预览的 `MultisetPairs`，每个模块选一个主定理。

## 原题与局部重建

同一原题先使用桥接器的基础动作，再补最多八个从原证自动收集的引理名。原证明项仅用于收集引理名和选切点。两个配置都未能重建任何一个完整定理。其中 `AbelSummation`、`PerfectPairings` 超出桥接器的 384 个判断限额，`CartanHilbertSchmidtNorm` 碰到 Lean 的心跳限额。

局部模式在原证明体中自动选取满足体积和依赖条件的最小切点，每个定理最多试两处。19 次尝试有 7 次重建成功，分布在 `AbelSummation`、`Eigenspaces`、`IntermediateFields`、`ClassFunctionMeans`。原定理接回后通过 Lean 内核，7 次的证明树都变大。见 [逐题日志](trials.log)。

## 局部排除的交接

用 gln 的 `pairs_eq_zero` 和 Mathlib 的多重集不交判据做领域桥接。检验的候选为 `pairs (a ::ₘ A) (a ::ₘ B) = 0`。原生搜索从两侧成员见证、零配对刻画和不交判据构造反证。接收端的直接搜索入口在两个对照中均推迟，数学前提完整保留。仅在有授权链接时收到并使用否证，撤去一侧成员见证后候选恢复未决。导出的证明通过独立 Ipse 重放与 Lean 核验。这是排除交接结果，`pairs_cons` 的等式证明并未由这条反证重建。见 [日志](exclusion.log) 和 [Lean 证明](Replay.lean)。

原来的范畴论适配器再次从 `base` 和 `trans` 的改写段得到通用后复合引理，第三个 `comp` 片段在暂缓直接搜索入口后仍可复用。两道 `Results/Main.lean` 原题的投影片段也重新通过定向请求及 Lean 重放。结论限于抽象投影片段。见 [源码对照](postcompose.log) 和 [高层片段日志](high-level.log)。

## 体积和源码

用原有 Portable 证明项共享器，固定每个原证最多四次替换。12 条原证均通过 Lean 核验和 JSON 往返，合计展开证明树从 4,185,493 降到 1,333,579 节点。这里没有测量源码、构建耗时或 Lean 堆内存。见 [逐题节点数](portable.log)。

`EndomorphismLifts` 用已有证明试了三个 Lean 写法。积累分支选用与此前相同的 5,778 个节点、源码从 2,629 降到 2,614 字节的中缀传递写法（本地 gln 提交 `fc91ed5b2`）。最短的直接复用 Mathlib 写法仍为 2,389 字节、8,971 节点。三种新表面写法全部通过原有公开接口检查。见 [改写对照](postcompose-renderings.log) 和 [补丁](EndomorphismLifts.patch)。

## 重放

设置 `GLN_LEAN_PATH` 指向 gln 固定版本的 Mathlib 及其他依赖缓存后运行 `sh replay.sh`。默认上游副本在 `data/gln`，可以用 `GLN_CHECKOUT` 指定。脚本在临时目录构建工具和 Lean 桥接器，再跑整题、局部、证明项体积、候选排除和高层投影片段。范畴论源码候选沿用 [原适配器的重放方法](../lean-source/README.md)。此轮没有跑 gln 全量构建和 comparator。

补丁中的上游材料遵循 [Apache 2.0](../LICENSE.gln)。
