# Ipse 怎样接续一场推演

一条推演可以在原题尚未解完时帮到另一题。工作区需要记住这条路用了什么、还缺什么，以及哪些问题正在等它。内核只需回答交来的构造是否满足另行给定的原题。

用 `ipse-live run DB --grow` 可以在两边都没拿到实参时先生成条件引理。见[从两份等待到换题复用的方法](../explore/generation/README.md)，包括导出未决切片、撤回前提和独立重放。

## 从一次等待到两条路线

给出 $f:A\to C$、$g:B\to C$、$k:C\to G$ 和 $a:A$、$b:B$。先找到 $f(a)$，就可以填上 $k$ 正在等待的 $C$，得到 $k(f(a))$。现在另一条路找到 $g(b)$。

- 如果只要一份证明，可以先把第二个 $C$ 放在一旁。工作区仍保留它的构造。
- 如果还要支持撤回前提，试着保留第二条路的依据。去掉 $a$ 后，第一份构造失效，第二份仍通过核验。这是对“两个 $C$ 可以共用一次处理”的反例。
- 工作区让第二个 $C$ 重新参与配对，唤醒原先等待它的 $k$。于是 $k(g(b))$ 也能交付。原题和撤回 $a$ 的新题分别核验。

这个过程只在受限的原子规则上自动区分支持。一次构造在某个环境下失效，尚不足以断言该环境中没有其他证明。[原生搜索](search.cpp)保存构造、应用、依赖与区分依据。[证明操作](terms.cpp)负责把引理代入接收题，并按同一组绑定核查。若接收题缺少授权，发送方已有的证明不能替它补上。

## 没有实参时先复合规则

`ipse-live run DB --compose --steps 100` 在工作区持续启用复合。即使没有 $A$ 的实例，$f:A\to B$ 和 $g:B\to C$ 也能产生 $\lambda x.\,g(f(x))$。只有内核接受这份构造才能发布。新规则继续参与复合与应用，跨题仍需授权链接和接收端核验。`instances` 链接不转发单独的复合规则。

复合在接收题内用一条规则的结果类型查找另一条规则的输入类型。只有两侧都有明确且不同的类型头时才略过该配对。别名、绑定或定义让形状无法确定时，仍交给核验器。两个方向各自按激活顺序翻页，迟到的规则会查找此前已激活的规则。

首次启用时旧规则也会获得配对任务。之后运行无需重复传入开关，`show DB --trace` 可看见 `enabled=compose.v1` 和 `via=compose`。一条 $A\to A$ 可以与自己反复复合，故以预算或指定答案为停止条件。循环本身交不出 $A$ 的实例。

## 沿目标反向请求

用 `ipse-live run DB --directed --steps 100` 在工作区持续启用反向请求。若目标是 $G$，已核验的规则 $g:C\to G$ 会引出对 $C$ 的请求。出现 $f:A\to C$ 后可继续询问 $A$。每个请求属于具体题面与局部绑定。相同请求共用一项记录，各条回填路径仍保留自己的规则。

`show DB --trace` 中的 `request` 显示待证条件，`route` 把目标、待证输入和规则连在一起。旧规则和迟到的规则都可以回应已有请求。能填入请求的应用获得优先机会，队列仍交替按普通顺序取工作。请求、回填路径和未扫描范围均保存在工作区，重启时无需再次传入开关。

一条多输入规则也能回应目标。给出 $\forall d,\ A(d)\to B(d)\to G$，Ipse 会先请求对象，绑定到 $u$ 后再请求 $A(u)$，随后请求 $B(u)$。每次代入都核验，并把带有剩余条件的规则作为独立对象保存。因此 $B(v)$ 即使先到，也只能等其他匹配的构造。反推检查有限次代入后能否得到**同一目标**。若目标还依赖未给出的实参，例如从 $f(x):P(x)$ 反推 $P(u)$，需要先获得相应的前向实例。

当请求优先派发一次代入，轨迹会输出 `dispatch`，并记录目标、规则、输入和核验结果。已在普通搜索中完成的代入仍可使用，其实际来源可沿证明的 `left`、`right` 查看。旧版定向工作区在首次续跑时会重查已有请求，以找回此前只检查单输入时遗漏的路线。

## 交接局部排除

将一个候选问题登记在原题下。候选文件沿用原题展开后的签名和局部上下文，目标写为待检查的条件。最后一个参数是对象理论中已经声明的空判断。工作区用候选条件到该空判断的函数类型检查排除。

```sh
ipse-live candidate DB OWNER LABEL CANDIDATE.question Empty --search-exclusion
ipse-live run DB --steps 1000
ipse-live show DB --trace
ipse-live exclusion DB OWNER LABEL EXCLUSION.question NEW.proof
ipse check EXCLUSION.question NEW.proof
```

`--search-exclusion` 在原题仍未决时发起有预算的局部求证。省略该开关仍可接收通过原有授权送达的证明。候选的具体证明和排除都在接收环境重新核验。首次排除可暂停该候选的额外见证探查，普通证明的发布与接收继续运行。若两边都交出了证明，轨迹同时保留两份材料并显示 `conflict`。

`candidate_result` 给出实际核验通过的构造，`candidate_pause` 给出暂停一次查找所用的依据，`candidate_job` 显示尚待检查的工作。撤前提会把仍有意义的候选带到新题面，由新题逐份重查证据。核验过的旧排除在原来的题面仍可重放。一次找不到构造始终是未决。

[三盏灯回归](../tests/live_exclusion.py)用题面给出的有限覆盖和局部约束求得全亮排除，随后在授权的另一题复核和使用。它还覆盖未决分支、冲突和撤前提。用下列命令可将同一份导出证明的应用树交给 Lean 检查。

```sh
python3 tests/live_exclusion.py build/ipse-live build/ipse --lean
```

目前由调用方显式提交候选条件，推演器从原有条件和覆盖证明中寻找排除。逐段枚举原猜想的候选和尝试放宽匹配条件留给后续阶段。

## 在线简并

在已构建的仓库根目录试这组题。左、右两题都缺少 `Pending`，但各自可以得到一个 $C$。接收题没有两题各自的 $X$、$Y$ 和转换规则，不能直接接收这两个 $C$。它可以复用两者共有的 $x\mapsto g(f(x))$。

```sh
work=$(mktemp -d)
db="$work/open.ipse"
p=examples/distill
build/ipse-live add "$db" left  "$p/open-left.q"
build/ipse-live add "$db" right "$p/open-right.q"
build/ipse-live add "$db" next  "$p/next.q" --defer f,g
build/ipse-live link "$db" left next live
build/ipse-live link "$db" right next live
build/ipse-live run "$db" --distill --steps 500 --until next
build/ipse-live show "$db" --trace
build/ipse-live theory "$db"
build/ipse-live proof "$db" next "$p/next.q" "$work/next.proof"
build/ipse check "$p/next.q" "$work/next.proof"
```

`--distill` 在该工作区持续启用两两提炼。每题只比较本题推导和明确送往本题的推导。`live` 链接允许立即送达，`after-root` 等源题完成，`instances` 不提供简并来源。导入的副本不会充当一个新的独立来源。批量提炼和在线提炼共用下面的重建检查。

查看 `show --trace` 中的 `discovered` 和 `target_inputs` 可找到引理编号、接收题和两个来源项。只有通过接收题前提检查的引理才会参与当地搜索。沿 `answer` 项的 `left`、`right` 回查 `via=law`，可以区分“发现过”与“这份答案实际用过”。本例有意暂停接收题直接使用 $f,g$，便于观察交接。可单独启用 `--compose` 或同时启用两者。

## 理论简并

给出两份原证 $g(f(u(a)))$ 和 $g(f(v(b)))$。它们先用不同的方法得到一个 $A$，再沿 $f:A\to B$ 和 $g:B\to C$ 得到 $C$。比较这两棵证明树，可以在出现差异的位置引入参数 $x:A$，得到 $\lambda x.\,g(f(x))$。把 $u(a)$ 和 $v(b)$ 分别代回去，两份推导都要恢复。这让一个只有 $c:A$ 和同一对规则的新问题也能复用这段推导。

工作区里已有答案时，直接指定题名。`distill` 读取所选题的全部已交付答案，`theory` 列出引理编号、不同来源数、目标类型、所需声明和证明项。

```sh
build/ipse-live distill research.ipse left right
build/ipse-live theory research.ipse
```

也可以从[两份独立证明](../examples/distill)开始。下例在新工作区中用 `1` 指第一条引理，已有工作区请用 `distill` 打印的 `law` 编号。

```sh
sh build.sh build --live
work=$(mktemp -d)
db="$work/research.ipse"
p=examples/distill
build/ipse check "$p/left.q" "$p/left.proof" --save "$work/left.bundle"
build/ipse check "$p/right.q" "$p/right.proof" --save "$work/right.bundle"
build/ipse-live distill "$db" --files \
  "$p/left.q" "$work/left.bundle" "$p/right.q" "$work/right.bundle"
build/ipse-live theory "$db" 1 "$work/export"
build/ipse replay "$work/export/law.question" "$work/export/law.bundle"
build/ipse replay "$p/left.q" "$work/export/1.rebuilt.bundle"
build/ipse replay "$p/right.q" "$work/export/2.rebuilt.bundle"
```

`theory` 会从保存的原证和替换位置重新构造每个实例，核对原题、声明依赖和整份证明的定义相等性。导出目录必须尚不存在。`ipse replay` 可以脱离工作区逐份核验引理和实例。要确认它们对应你原来提出的问题，请保留独立的原题文件。

把引理接入第三题时，`--defer f,g` 让搜索暂不从这两条规则起步，题面仍授权使用它们。若删去其中一条或更改它的类型，`use` 会拒绝引入这条引理。`use` 将请求存入工作区，下一次 `run` 继续处理。

```sh
build/ipse-live add "$db" next "$p/next.q" --defer f,g
build/ipse-live use "$db" 1 next
build/ipse-live run "$db" --until next
build/ipse-live proof "$db" next "$p/next.q" "$work/next.proof"
build/ipse check "$p/next.q" "$work/next.proof"
```

[当前提炼器](../explore/distill.cpp)比较给足参数的应用项，也尝试[从单份证明抽出的候选](../explore/README.md)。差异两侧都重复时才共享同一个参数，参数的类型可以依赖前面的参数。候选须有参数并保留至少两次 `given` 引用。它只保留引理实际引用的声明及其依赖，不声称找到了逻辑上的最弱前提。

一条引理至少要能还原两份不同的推导。展开证明内部定义、化简函数应用、去掉未用声明和局部变量后相同的推导只计一次。没有找到这样的引理会报告 `unresolved`。这项操作只处理原生证明包和工作区答案，尚未直接读取 Lean 证明。

## 中断后接手

`run DB --distill --compose --steps 0` 只登记两种操作和旧材料的补扫范围。之后 `run DB --steps 50` 即可继续。首次启用会固定旧材料的最大编号，逐页登记相遇任务。新材料直接参加当前计算。重复启用同一操作不会从头排队。升级旧工作区时，首次运行会额外从已保存的规则建立索引，保留原有任务和激活序号。

`show DB --trace` 的 `backfill_job` 给出尚未扫完的操作、游标和上界。一个补扫页及其后续任务共同提交。中断后使用原库或 `backup` 生成的一致性副本恢复。没有补扫页只表示旧材料登记完毕，其他工作仍可能排队、被中止或尚未得到答案。


在仓库根目录构建。工作区工具依赖 SQLite 3，独立核验器可用 `--verifier-only` 单独构建。下面用仓库里的第一组原题示范交接。该目标也能独立解出，不能凭本例认定用了新引理。

```sh
sh build.sh build --live
work=$(mktemp -d)
db="$work/research.ipse"
pair=tests/live_holdout/01
build/ipse-live add "$db" source "$pair/source.q"
build/ipse-live add "$db" target "$pair/target.q"
build/ipse-live link "$db" source target live
build/ipse-live run "$db" --steps 10
build/ipse-live show "$db" --trace
build/ipse-live backup "$db" "$work/saved.ipse"
```

换一个进程，拿原工作区或一致性备份继续。把下列路径替换为上一步的临时目录。

```sh
work=/path/to/the/saved/directory
db="$work/saved.ipse"
q=tests/live_holdout/01/target.q
build/ipse-live run "$db" --workers 1 --steps 128 --until target
build/ipse-live proof "$db" target "$q" "$work/target.proof"
build/ipse check "$q" "$work/target.proof" --save "$work/target.bundle"
build/ipse replay "$q" "$work/target.bundle"
```

`link` 只开通所写方向。默认 `live` 可以在源题完成前发布引理，`instances` 仅交接实例，`after-root` 等到源题已有答案。加题时传 `--compact` 可推迟区分，随后用 `refine DB NAME` 开启补查。用 `withdraw DB OLD NEW a` 保留旧题并创建去掉给定前提 $a$ 的新题。导出新题的答案时要提供对应的新题面。

## 哪些东西能带走

| 材料 | 保存的内容 | 谁来读 |
| --- | --- | --- |
| SQLite 工作区 `research.ipse` | 题面、证明、绑定、待办、尝试、发布与检查点 | `ipse-live` |
| [文本快照](../bootstrap/NETWORK.md) `network.ipse` | 首行为 `ipse1 network` 的有序片段、选择和跨题引用 | `network` 检查结构，Lean 复核领域证明 |
| 原题和证明包 | 可独立核验的具体交付 | `ipse replay` |

同一时刻一个原生调度进程持有写入权。提交结果和后续任务在同一事务内完成，恢复时重新派发未提交的尝试。搬迁活动数据库请用 `backup`，直接复制主文件可能丢失仍在 WAL 中的更新。Lean 接手续用原题和步骤重建局部环境，重验已处理的发布前缀。

`--steps` 限制本次全体工作者的派工次数，`--ms` 和 `--bytes` 在派工前检查，已发出的工作仍可完成。到限、没有可派任务和缺少可交付证据均不构成否证。格式改名涉及记录头、SQLite 标识和 Lean 声明身份。请保留旧工作区原件，单改扩展名无法迁移内容。

更多细节见[完整计划](../PLAN.md)、[持久化设计](../PERSISTENCE.md)与 [Lean 交接](../bootstrap/README.md)。
