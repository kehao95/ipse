# 从未决题生成可用的推演

[第二层的目标](../../theory/GENERATION.md)是找出一条从已授权材料到交付物的路。下面三个入口分别用原题核验器、Lean 和有限问题的专用检查程序复核。它们共用 `.ipse` 网络记录，证据的适用范围各自保留。

## 一道仍然未决的题可以教会另一题什么

在仓库根目录运行。需要 C++20、SQLite 和 Python 3。

```sh
sh build.sh build --live
w=$(mktemp -d)
v=build/ipse-live
"$v" add "$w/one.db" open examples/growth/open.q
"$v" run "$w/one.db" --grow --steps 500
"$v" frontier "$w/one.db" open "$w/open.ipse"
python3 -B -m explore.generation gaps "$w/open.ipse" open
"$v" save-methods "$w/one.db" open "$w/plans.ipse"

"$v" add "$w/two.db" new examples/growth/renamed.q
"$v" load-methods "$w/two.db" new "$w/plans.ipse"
"$v" run "$w/two.db" --steps 600
"$v" show "$w/two.db" --trace
"$v" proof "$w/two.db" new examples/growth/renamed.q "$w/new.proof"
build/ipse check examples/growth/renamed.q "$w/new.proof" --save "$w/answer.bundle"
build/ipse replay examples/growth/renamed.q "$w/answer.bundle"
```

[第一题](../../examples/growth/open.q)有 `f : Z → A`、`g : Z → B` 和 `k : A → B → G`。没人给出 `Z`。从 `G` 反推，`A`、`B` 两个位置都在等。两边的构造可以先相遇，得到 `λz. k (f z) (g z)`。这证明了 `Z → G`。第一题的 `G` 仍然未决。

`frontier` 导出当前请求及已有路线。`gaps` 输出的 `J0` 是根，其他编号按 `node` 行从零计。`repairs` 只把当前切片上没有来源的叶子当作可补条件。结果只适用于该切片，不能排除后来长出另一条证明。要断点续推，请保留数据库或用 `backup` 复制。

`save-methods` 只保存应用顺序与重复位置。文件没有源题里的名字、证据或授权。[第二题](../../examples/growth/renamed.q)在新的数据库中，用自己的 `p,q,m` 重建 `NewX → More`，交给 `use`。跟踪中可见 `instantiate`。删去 `q` 后，方法本身补不出 `Second`。普通搜索仍能独立尝试别的证明。

## 同一轮搜索里的变化

- `--grow` 在工作区持续启用目标反推、条件构造和方法提取。已存在的请求与材料会被重新检查。`specialize` 从结论确定参数，`suggest` 从另一个尚缺输入的构造取候选项，`meet` 把构造接进等待中的参数位置。相同义务可以试用同一个参数，保留原来分开的路线。每份新证明在本题下检查后才发布，立即触发等待它的请求。
- 跨题使用仍由 [live 链接](../../live/README.md) 授权。`withdraw` 撤回前提后，`repair` 可以把依赖的局部假设抽成参数。接收题须自行补足参数。来源不兼容的声明不会被当作新公理。`oppose DB OWNER EMPTY` 为该题请求相反方向的构造，检查得到的是通往指定空类型的函数，单纯搜不到证明不会生成排除依据。
- [原生回归](../../tests/generation/live.py)包含只接一侧、两题都未决、晚到的另一侧、共同见证不一致、撤前提、损坏的方法、备份后续推等对照。它还从交付物沿实际依赖反查参与合成的两份材料。

当前从结论反推使用单向一阶匹配。复杂依赖仍可走原来的逐项绑定。相同题面、构造形状和支持集的路线只挑一份参与试探性配对。方法提取只处理能展开为有限应用树的证明，最多 32 个外层参数、128 个节点，每次重建限 8192 次候选尝试。搜索受这些选择影响，未决不能解释为不可能。

## Lean 自举

```sh
sh tests/generation/lean.sh
IPSE_GENERATION=1 sh bootstrap/survey.sh
```

环境见[自举说明](../../bootstrap/README.md)。[生成器](../../bootstrap/GenerateProof.lean)从递归证据和目标类型取候选规则。面对自然数后继步，先从一项请求追踪所有前驱需求，按局部规则顺序组成联合归纳命题，再把投影交回各题。每项只取首条匹配的后继律，至多 24 项。缺起点或只有同层循环的对照保持未决。重放环境不含搜索程序。

[原始记录](../../bootstrap/survey.tsv)两组均证明 9/324。[开启生成后的记录](../../bootstrap/generation.tsv)中，空历史证明 14 条，309 条未决，1 条达到切片上限。允许历史证明 15 条，307 条未决，2 条达到上限。新增的跨题证明是 `Ipse.Rules.reachable_mono`，同时 `Ipse.Rules.critical` 从未决变为达到上限。这是对已知题库的复测，尚不能据此判断在新题和相同总成本下的收益。默认不打开新规则，便于复现原对照。

## 有限问题上的反例、求差与共同简并

```sh
w=$(mktemp -d)
for t in paired positions; do
    q=tests/generation/$t.json
    python3 -B -m explore.generation solve "$q" "$w/$t.ipse"
    python3 -B -m explore.generation verify "$q" "$w/$t.ipse"
done
```

`solve` 写入新文件，保留题面、生成步骤或反例。`verify` 针对另行给定的原题检查证据，拒绝题面、引用或记录的改写。`--limit` 限制生成中的计数操作，耗尽返回 `unresolved`。`network` 单独运行只检查结构。下面的数学结论由 Python 逐项检查，不会进入原生证明库充当已证引理。

| 题型 | 生成物与边界 |
| --- | --- |
| `path` | 有限正向规则的一份有根记录，或含起点、对规则封闭且缺少目标的集合 |
| `reach` | 各目标按包含极小的条件集合及相对当前前提所缺的部分。`[inputs,head,switch]` 的空开关表示无条件 |
| `separate` | 从错误合并导致的冲突出发，找出能拆开的动作序列和读数，或给出该动作族内无法拆分的闭合集合。[四个位置](../../tests/generation/positions.json)需要先做 `s` 再读 `o` |
| `conflicts` | 在已给读数下找出前提和多对合并的联合冲突，再从 `offers` 中列出极小补充方案 |
| `pattern` | 对带类型构造树提取共同模板，保留相同参数列。只保证能重建原实例 |
| `polynomial` | 对有理多项式更新从目标向前驱回代，扩充线性基直到闭合，或交出真实违反目标的动作序列。[双目标](../../tests/generation/paired.json)会产生题面未提供的 `z − xy` 方向 |

[输入样本与独立对照](../../tests/generation/check.py)包含循环、重复使用、删项、伪造记录和有限穷举比较。
