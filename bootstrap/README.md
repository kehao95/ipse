# 从 Lean 自举到跨题复用

**Ipse 从证明途中截取一段推理，把它实际用到的局部条件变成参数。** 新题可以换对象、换局部变量名、换用途。只要能在新环境里重建同一份构造，并且补齐剩余条件，就能沿用这段推理。

[固定的 324 题自举](SURVEY.md)只对原 23 个模块逐题隐藏证明，不提供指定规则，分别测量空历史和跨题复用。运行 `sh bootstrap/survey.sh` 可生成两份包含未决题的网络，并关闭搜索器重放。新增的 [L2 证明](../theory/GENERATION.md)在冻结题面全部完成后才加载，参与公理审计，不计入这批成绩。

使用 `IPSE_GENERATION=1 sh bootstrap/survey.sh` 可以让 Ipse 从递归证据选择归纳规则。另见[联合归纳、换题复用和对照](../explore/generation/README.md)及[逐题结果](generation.tsv)。

## 一个没有预先命名的引理

在 [Discovery](../theory/Discovery.lean) 中，`Offers.mono` 证明扩大可用构造集会保留已有答案。Ipse 在证明这道题时，取出其中一个归纳分支，闭合后得到如下条件构造。这里省略了类型参数。

$$
N ⊆ M,\quad \mathrm{link}(r)\in N,\quad
\mathrm{Offers}(M,Q,y)
\quad\Longrightarrow\quad
\mathrm{Offers}(M,P,r.\mathrm{build}(y)).
$$

这个分支已经用不上「原来在 $N$ 中得到 $y$」的证明。归纳假设变成了一个独立前提，只要后来者能在 $M$ 中给出 $y$ 即可。第二题 `shortcut` 正好需要这一点。Ipse 在同一棵树中两次使用这条引理，分别绑定到两个不同构造。搜索器没有收到应该截取哪一段、如何给它命名或在哪道题使用的指示。

[对照](controls.sh)在独立 Lean 进程中给出同一份后题。保留原有规则，空历史和仅整题历史都需要 21 个证明项标记，加入子证明后为 17 个。暂不把 `Offers.apply` 列为后题直接可用的规则，整题历史未决，子证明历史仍能接通。`History.refineAt_preserves` 暂不列出 `Prod.ext` 后也能接通，证明从原来的 15 个标记增至 19 个。**历史引理内部仍然使用这些规则。对照撤掉的是直接搜索入口，没有撤掉数学依据。** 标记数不计建立候选网络、载入证明体与核验的开销。

## 运行和接力

在仓库根目录使用 C++20 和[理论层](../theory/README.md#复核)同一套 Lean 4.36.0 与预编译 Mathlib。首次运行先执行 `lake exe cache get`。执行第一行，把它打印的 `work=...` 复制到终端，再执行后面的命令。

```sh
sh bootstrap/run.sh

net="$work/evidence/network.ipse"
"$work/bin/network" "$net"
sh bootstrap/run.sh --replay "$net"
sh examples/lean/run.sh "$work"
sh bootstrap/transfer.sh "$work"
sh bootstrap/grow.sh "$work" "$net" bootstrap/cases/A.lean
```

- [自举](run.sh)在临时目录冻结一份去掉 14 个证明体的源码。12 条由 Ipse 求应用树，另 2 条由[观察程序](observe.cpp)找区分见证，再由 [Lean](Observe.lean) 对任意历史证明另一字符不能区分。全部理论模块重新编译并[检查公理](../theory/Audit.lean)。第二轮关掉两个 C++ 搜索器，用新目录重建并逐字节对照。
- 单个 `.ipse` 文件足以传递本批证据。完整复验还需要相同的源码、[目标表](targets)和工具链。也能传 `--replay "$work/evidence"` 额外核对逐题文件。只读网络结构可独立执行 `sh build.sh /tmp/ipse-view --network-only` 后运行 `/tmp/ipse-view/network "$net"`，无需 Lean。
- [续题](grow.sh)以原网络为前缀，在新的 `branch=...` 目录中生成 `network.ipse`。后题可继续从这里出发。前缀用 `-` 表示空网络，可连续给多个受信的 Lean 文件，每题在新进程执行。设置 `IPSE_SNAPSHOT="$branch/network.ipse"` 并用同一个前缀与题面再跑，可重放成功的扩展。新题写法见 [A](cases/A.lean)，领域定义由 Lean 导入。请用初次完整自举输出的工作目录作第一个参数。

## 用持续工作区验证 C 题的共同绑定

[测试脚本](live_binding.py)只向原生工作区提交 C 的局部参数、允许的构造规则和最终目标。它先生成等待 `Tree large request fee` 的请求，再备份工作区。另一个题只发布由叶构造和可用性条件得到的部分规则。C 复核并使用这次发布，回填同一个 `request` 和 `fee`。输出的 `C.lean` 保留 [原声明](cases/C.lean)，用原生生成的证明项重建存在见证。叶构造在这里单独发布，未调用 `tree_mono` 的完整证明。

从仓库根目录运行，沿用本项目匹配 Lean 4.36.0 的 Mathlib 环境。

```sh
root=$(pwd -P)
. "$root/theory/env.sh"
work=$(mktemp -d)
sh build.sh "$work/bin" --live
python3 bootstrap/live_binding.py "$work/bin" "$work/out"
cp theory/Frontier.lean theory/Network.lean "$work/out"
(
  cd "$work/out"
  export LEAN_PATH=".$libs"
  lean -DwarningAsError=true -o Frontier.olean Frontier.lean
  lean -DwarningAsError=true -o Network.olean Network.lean
  lean -DwarningAsError=true C.lean
)
```

## 冻结后首次运行的四道题

以下首次运行的顺序据实验记录整理。当前仓库能复核公开题的结果，不能独立核实当时的封存时序。独立出题者提前封存题面。冻结方法后，每题从同一网络单独分支，搜索预算与原题相同，不接收同批其他题的结果。表中数字是 Ipse 应用树的标记数。四个策略由 `IPSE_POLICY` 选择。

| 题目 | 空历史 none | 仅整题 roots | 仅子证明 parts | 全部 all |
| --- | ---: | ---: | ---: | ---: |
| [A 追加后的读数与标签](cases/A.lean) | 未决 | 未决 | 13 | 13 |
| [B 两点代价比较](cases/B.lean) | 15 | 15 | 11 | 11 |
| [C 扩大前提后保留费用](cases/C.lean) | 未决 | 未决 | 15 | 15 |
| [D 将稳定性换到另一个对象](cases/D.lean) | 未决 | 未决 | 未决 | 未决 |

A 使用 `refineTask_exact` 的子构造，B 两次使用 `Residual.unique` 中的单向比较，C 使用 `tree_mono` 的叶子分支。D 的否定另有[独立 Lean 反例](cases/Counterexample.lean)。前三题由 1 道增至 3 道，D 的未决不计为判否。这是一次小规模近邻迁移，未比较同等墙钟时间或更强的搜索方法。题面现已公开，后续运行只算[回归](transfer.sh)。

## 为什么保留两种检查

[网络表示](NETWORK.md)区分候选边、实际使用和跨题来源。原生核验器只在给定边成立的条件下检查组合。Lean 重新生成题面、条件绑定和局部操作，重建原声明所要求的证明，并再次检查发布的引理。把某个引用改到另一条真实存在的边，可能仍是一张结构合法的图，完整重放会拒绝变化的依据。

首版由人选题并列出基础引理、构造子和归纳规则。[适配器](Bridge.lean)有固定的单步操作和 384 个局部判断的预算。它只从实际选中的树里抽取构造，保留整题及含多步推理的内部片段，同一题内对重复类型只发布一次。其余路径仍可在网络中查看。未决、超预算、当前环境无法使用某个引理，都不能推出原题为假。
