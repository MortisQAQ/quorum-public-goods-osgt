# 多人开源博弈论中的联盟稳定性与容错韧性：精确界、刚性分类与 Lean 4 形式化

Jiao Haonan · 未发表研究手稿，2026 年

## 摘要

每名参与者提交一个程序。只要公共证明系统能够证实指定邻居中有足够多人出资，该程序便选择出资。设计者希望一人退出造成的损失足以遏制背叛，同时又希望一份程序发生故障后，尽可能多的人继续出资。设参与者有 $N$ 人，回报系数 $1<r<N$ 与正的出资成本均为有理数，记 $q=\lceil N/r\rceil$。在证明预算充分大时能以纳什均衡维持全员出资的可行设计中，任意替换一人的程序后，其余人中可保证继续出资的最多人数，在 $q$ 整除 $N$ 时为 $N-q$，否则为 $N-q-1$。两种最优值都能由对所有纯策略联盟具有可转移效用稳定性的设计达到。满足这一稳定性的无自环设计若达到 $N-q$，参与者必分成若干个 $q$ 人组，组内每人都要求其余成员全部出资。对于本文所研究的两种收益，只需检验有限种常值程序干预，就能判定指定程序配置能否稳定地维持全员出资。

## 三项主要结果

1. **最优值。** $N$ 能被 $q$ 整除时，最优设计多保住一名出资者。即使替换后的程序仍然出资，故障者也不计入其中。
2. **等号条件。** 对所有联盟均满足可转移效用稳定性，至少需要 $N(q-1)$ 条有向边。在绝对容错上界处，具有该稳定性的无自环设计恰好是彼此分离的 $q$ 人组，组内双向完全连接，每人都要求其余成员出资。
3. **为何可以化为图上的问题。** 先记录联盟偏离后的行动，再同时把所有联盟成员的程序替换为输出对应行动的常值程序。在能准确实现所有常值干预的预算下，成员行动不变，联盟外的合作者只可能增加。如果增加联盟外的合作不会使一次偏离失去阻挡作用，只需检验有限种常值干预。

## 1. 设计问题

取回报系数 $r=2$，出资成本 $c=1$。六人和五人都给出 $q=3$。表 1 的容错人数，对指定设计的所有充分大预算，均是遍历故障位置和**任意**替换程序后，其余出资人数的最小值。纳什与完全可转移效用稳定性均针对全员出资的指定程序配置。组内全票指每人都要求其他成员全部出资。

**表 1. 背叛所需损失相同的两种人数。**

| 人数与设计 | 有向边数 | 保底出资人数 | 纳什 | 完全 TU 稳定 |
|---|---:|---:|---|---|
| 六人，全票完全图 $K_6$ | 30 | 0 | 是 | 是 |
| 六人，有向环 $C_6$ | 6 | 0 | 是 | 否 |
| 六人，两个有向三角环 $C_3^{\sqcup 2}$ | 6 | 3 | 是 | 否 |
| 六人，两个双向全票三角组 $K_3^{\sqcup 2}$ | 12 | 3 | 是 | 是 |
| 五人，三个全票枢纽、两个零配额参与者 | 12 | 1 | 是 | 是 |

**三角组内发生故障。** 在两种三角组设计中，把一人换成总是背叛的程序，都会使其所在组停止出资。另一组三人不检查故障者，因此替换程序再长也能继续出资。两种设计的联盟激励却不同。在有向三角环中，若一人背叛，其前驱可以承诺无条件出资。两人的联盟由此把退出人数限制为一人，节省一单位出资成本，两人合计损失的公共收益只有 $2r/N=2/3$，可供分配的净收益为 $1/3$。

**五人中发生故障。** 三个枢纽各检查其余四人，两个零配额参与者不检查任何人。若一个枢纽的程序被替换，两个零配额参与者仍出资。若被替换的是零配额参与者，则至少另一名零配额参与者继续出资。两种情形下，替换为常值背叛程序都恰能达到相应下界。

为何五人无法保证还有两人出资？纳什均衡要求单人背叛至少造成三人退出，其中包括背叛者本人。若能保住两人，从每个人开始的退出集合就都必须恰有三人。若从 $v$ 开始的退出过程波及 $x$，从 $x$ 开始就只能波及前一退出集合中的人。既然两集合等大，它们只能相同。于是五人必须恰好分成若干个三人组，这是不可能的。第 4 节将这一观察推广为最优容错界，并说明为何在等号处，抵御联盟偏离还需要组内双向完全连接。

条件出资机制已有选择最大相容出资水平或行动向量的方法 [Reischmann and Oechssler (2018)](https://doi.org/10.1016/j.jpubeco.2018.02.009) · [Heitzig (2025)](https://doi.org/10.3390/g16060058)。带锚核和异质配额核提供了逐轮剥离的视角 [Bhawalkar et al. (2012)](https://doi.org/10.1007/978-3-642-31585-5_40) · [Chitnis et al. (2013)](https://arxiv.org/abs/1304.5870) · [Baxter et al. (2011)](https://doi.org/10.1103/PhysRevE.83.051134) · [Goltsev et al. (2006)](https://doi.org/10.1103/PhysRevE.73.056101)。网络门槛博弈的门槛决定最优反应。本文中，局部门槛决定程序如何行动，收益则取决于所有人的出资 [Langtry et al. (2024)](https://arxiv.org/abs/2406.04540)。程序均衡及其基于证明与模拟的做法提供了策略框架 [Tennenholtz (2004)](https://doi.org/10.1016/j.geb.2004.02.002) · [Critch (2019)](https://doi.org/10.1017/jsl.2017.42) · [Critch et al. (2022)](https://arxiv.org/abs/2208.07006) · [Oesterheld (2019)](https://doi.org/10.1007/s11238-018-9679-3) · [Cooper et al. (2024)](https://arxiv.org/abs/2412.14570)。本文借助 Duclaux 等人的有界模态规则实现最大可行出资集合，并结合任意程序偏离、联盟判据与故障后最优设计加以分析 [Duclaux et al. (2026)](https://arxiv.org/abs/2611.33193)。相关研究也考察了中介机制的联盟稳定性、公共品制度的可行规模，以及有传染效应的网络形成中出现的完全图结构 [Monderer and Tennenholtz (2006)](https://cdn.aaai.org/AAAI/2006/AAAI06-110.pdf) · [Kosfeld et al. (2009)](https://doi.org/10.1257/aer.99.4.1335) · [Bougheas (2022)](https://doi.org/10.1016/j.mathsocsci.2021.10.006)。

## 2. 从程序偏离到退出集合

每个顶点 $i$ 提交一个有限的确定性程序。全体参与者提交的程序，合称程序配置 $\pi$。公共证明系统根据整个配置，判断公式能否在给定推导长度预算内得到证明。程序可以直接返回常值，可以按证明搜索的结果选择两个后续程序之一，也可以按子程序的行动选择分支。给定公共证明系统后，每个程序都有唯一行动。联盟偏离时，先替换选定的程序，再对整个配置求值。

边 $i\to j$ 表示 $i$ 检查 $j$ 是否出资。因此，退出会向前驱传播。记 $H_i$ 为 $i$ 的出邻居集合，$\tau_i$ 为其邻域合作配额。指定程序在预算 $k$ 内能证明至少 $\tau_i$ 个不同邻居选择出资 $\mathrm C$ 时出资，否则背叛 $\mathrm D$。程序的查询公式，是各个满足人数要求的邻居选集所对应的出资合取式的析取。若对每个 $i$ 均有 $\tau_i\le |H_i|$，则设计**可行**。除非另有限制，配额可以取零，图也允许自环。边集约束的是指定程序可以查询哪些行动原子。

取互不相交的初始背叛者 $D$ 与无条件合作者 $S$。从 $X_0=D$ 开始，每轮剥离其余邻居已不足以满足配额的参与者，$S$ 中的成员不受剥离约束：

$$
X_{t+1}=X_t\cup\{u\notin S:\ |H_u\setminus X_t|<\tau_u\},\qquad L(D,S)=X_N .
$$

这一递增过程至多经过 $N$ 步就稳定。最终退出集合的补集，是避开 $D$ 的最大自持集合，其中 $S$ 不必满足配额。记 $A_v=L(\{v\},\varnothing)$。若一个预算能对所有常值干预准确实现剥离结果，就称为该设计的**规范预算**。具体说，对每对互不相交的 $D,S$，令 $D$ 提交常值 $\mathrm D$，令 $S$ 提交常值 $\mathrm C$，其余人运行指定的邻域配额程序，背叛者集合恰为 $L(D,S)$。

**B1. 退出集合的实现。** 图和配额固定后，所有充分大的预算都是规范预算。对于任意预算，只要初始背叛者均不出资，且 $D\cup S$ 外的参与者运行指定程序，$L(D,S)$ 中的每个人都不会出资。这一单向结论不限制 $S$ 中的人提交什么程序。

*证明。* 对剥离轮次归纳。新退出的参与者还可能出资的邻居太少，无法满足配额。证明系统的可靠性排除了证明其查询公式的可能，程序因而按默认分支背叛。

反过来考虑常值干预。令 $U=V\setminus L(D,S)$，$\Phi$ 为断言 $U$ 中所有人出资的合取式。对 $U$ 中每名诚实参与者 $w$，在 $U$ 内选出 $\tau_w$ 名邻居。从 $\Phi$ 投影出他们的行动原子，取合取，再将这一见证引入查询公式 $G_w$ 的析取式。固定图与配额后，所用行数以及扣除预算数码后的公式原始大小，均可用与 $k,D,S$ 无关的常数控制。各行动原子计入的源码，要么是常值程序，要么是大小为 $O_{G,\tau}(1+\log k)$ 的指定程序。因此可构造长度为 $O_{G,\tau}(1+\log k)$ 的 $\Phi\to G_w$ 推导。

令 $f=\lfloor k/2\rfloor$。先对上述推导作内化，再使用有界模态分配，将查询证明的预算放宽到 $k$。由 $\Box_f\Phi\to\Box_kG_w$ 与搜索成功规则，可推出 $w$ 出资。对于无条件合作者，直接用常值分支得到 $\Box_f\Phi\to\mathrm{plays}(w,\mathrm C)$。合并这些蕴涵，得到 $\Box_f\Phi\to\Phi$ 的推导。计入模态数码后，其长度仍为 $O_{G,\tau}(1+\log k)$。当 $k$ 充分大时，有界 Löb 定理给出长度不超过 $\lfloor k/4\rfloor$ 的 $\Phi$ 推导。将其与 $\Phi\to G_w$ 合用，计入最后一行，仍能在 $k$ 内证明每名诚实参与者的查询公式。固定设计后，这些界对所有 $D,S$ 一致成立。技术报告给出具体常数及预算不等式。$\square$

**B2. 同时进行常值程序替换。** 在任意规范预算下，设联盟 $C$ 提交该语言中任意程序，记所得行动向量为 $a$。令 $D=\{i\in C:a_i=\mathrm D\}$，$S=C\setminus D$。先记录这次偏离产生的全部行动，再同时将各成员的程序替换为输出其原行动的常值程序。新的退出集合为 $L(D,S)$，它包含于原来的背叛者集合。两次求值中，各成员的行动相同。

*证明。* 原配置中 $D$ 的成员已经背叛。把 $S$ 作为不受剥离约束的集合，应用 B1 的单向结论。对于常值配置，规范预算保证退出集合恰为 $L(D,S)$。初始背叛者一直留在退出集合中，无条件合作者一直留在集合之外。这里比较的是两个完整配置，无需假设原配置中的推导在换源码后仍然成立。$\square$

可行设计无初始背叛时无人被剥离，故指定程序配置在任意规范预算下都实现全员出资。固定允许偏离的联盟以及针对这一基准的阻挡判据。若在保持成员行动不变时，联盟外新增出资者不会使阻挡判据失效，那么 B2 可将任意满足判据的偏离化为同样满足判据的常值干预。常值程序本身也是允许的提交，因此只需检验常值干预。

## 3. 多大的退出损失足以遏制偏离？

在线性公共品博弈中，一名原先出资的参与者改为背叛并造成退出集合 $A_v$，其收益变化为

$$
c-\frac{rc}{N}|A_v|.
$$

他省下出资成本 $c$，但也少得一份公共收益。若联盟 $C$ 采用常值干预，由 $D\subseteq C$ 背叛，其余 $S=C\setminus D$ 无条件出资，记 $\ell=|L(D,S)|$。联盟成员的总收益变化为

$$
c|D|-\frac{rc}{N}|C|\ell .
$$

在门槛公共品博弈中，出资人数达到公共品供给门槛 $T$ 时，每人都获得收益 $B$。两种博弈的出资者都付出成本 $c$。在线性博弈中，每人获得的公共收益为出资人数乘以 $rc/N$。在门槛博弈中，$\ell$ 人退出后公共收益消失，当且仅当 $T+\ell>N$。

若一人独自偏离能严格增加自己的收益，就违反纳什条件。若联盟偏离使每名成员都严格获益，则构成**严格阻挡**。若所有成员均未受损且至少一人严格获益，则构成**弱阻挡**。允许联盟内部转移收益。若没有联盟能通过偏离增加成员总收益，则称设计对**可转移效用**（TU）联盟稳定。联盟人数上限为 $m$ 时，允许所有人数不超过 $m$ 的非空联盟。$m=0$ 时，基准配置一旦实现指定行动，带人数上限的稳定性判据不再附加阻挡约束。

**E1. 均衡的精确判据。** 设 $N>0$，固定一个可行设计及**该设计的任意规范预算**。表 2 判定指定程序配置在全员出资时的稳定性。线性博弈参数 $r,c>0$ 和门槛博弈参数 $0<c<B$ 均为有理数，且 $T\in\{0,\ldots,N\}$。联盟检验遍历所有人数不超过 $m$ 的非空联盟 $C$，以及每个非空子集 $D\subseteq C$。

**表 2. 规范预算下的精确判据。**

| 收益类型 | 稳定性与人数上限 | 判据 |
|---|---|---|
| 线性 | 纳什、严格强均衡，以及 $m\ge1$ 时的严格或弱稳定性 | 对每个 $v$，$r\lvert A_v\rvert\ge N$ |
| 线性 | 联盟人数上限为 $m$ 的 TU 稳定性 | 对上述每一对 $C,D$，$\lvert C\rvert r\lvert L(D,C\setminus D)\rvert\ge N\lvert D\rvert$ |
| 门槛 | 纳什、严格强均衡，以及 $m\ge1$ 时的严格稳定性 | 对每个 $v$，$T+\lvert A_v\rvert>N$ |
| 门槛 | 联盟人数上限为 $m$ 的弱或 TU 稳定性 | 对上述每一对 $C,D$，$T+\lvert L(D,C\setminus D)\rvert>N$ |

*证明。* 两种博弈中，固定联盟成员的行动，联盟外的出资增加不会降低成员收益，故可应用 B2。$D=\varnothing$ 的常值干预仍实现全员出资。在线性博弈中，只要有人退出，仍出资的成员就会严格受损。因此严格或弱阻挡必须由联盟全员背叛。此时没有无条件合作者，退出集合包含联盟内每个 $v$ 的 $A_v$，所以单人判据足以阻挡这类偏离。反之，单人判据失效即可找到有利的单人偏离。将成员的收益变化相加，得到线性博弈的 TU 判据，其中等号允许成立。

在门槛博弈中，公共收益一旦消失，每名成员都损失 $B$，超过任何人省下的成本。若公共收益仍在，背叛者多得 $c$，无条件合作者的收益不变。这给出弱阻挡与 TU 阻挡的判据。严格阻挡要求公共收益仍在且联盟全员背叛。再用单人退出集合的包含关系，得到严格稳定性判据。若单人判据失效，则有单人阻挡。$\square$

**E2. 统一的充分大预算。** 固定 $G,\tau$ 后，存在一个预算下界。对不小于它的所有预算、两种博弈的所有允许收益参数，以及表中所有人数上限，E1 同时成立。取 B1 给出的下界即可。

## 4. 最优容错界与等号条件

**R1. 任意替换下的精确容错界。** 设有理数 $1<r<N$ 且 $c>0$，记 $q=\lceil N/r\rceil$。若存在下界 $K$，使对所有 $k\ge K$，指定程序配置以纳什均衡维持全员出资，且对每个顶点 $v$ 及其任意替换程序，至少有 $s$ 名程序未被替换且仍然出资的参与者，则称该可行设计能保证 $s$ 人继续出资。最优保证为

$$
s^*(N,r)=
\begin{cases}
N-q,&q\mid N,\\
N-q-1,&q\nmid N .
\end{cases}
$$

两种数值都能由在所有充分大预算下满足完全 TU 稳定性的设计达到。替换程序可以依赖 $k$，有限源码可以任意长，也可以选择出资。

**上界。** 取一个同时达到容错保证下界和规范预算下界的预算。常值背叛属于允许的替换，故对每个 $v$，保证人数都不超过 $N-|A_v|$。E1 给出 $|A_v|\ge q$。若能保证 $N-q$，所有 $|A_v|$ 都等于 $q$。若 $x\in A_v$，则稳定的退出集合 $A_v$ 包含初始背叛者 $x$，所以 $A_x\subseteq A_v$。两者等大，故 $A_x=A_v$。反之，$A_x=A_v$ 蕴涵 $x\in A_v$，因为 $x\in A_x$。所以按 $v\mapsto A_v$ 的取值分组，$V$ 恰好分成若干个 $q$ 元块。若 $q$ 不整除 $N$，就必有某个单人退出集合至少含 $q+1$ 人。

**达到上界的两种构造。** 当 $q$ 整除 $N$ 时，使用彼此分离的 $q$ 元完全图。组内任意不同顶点之间均有双向边，每人的配额为 $q-1$。一人改用常值背叛程序，恰好导致本组退出。否则，选取 $q$ 个枢纽。每个枢纽检查其他所有人，配额为 $N-1$。其余参与者没有出边，配额为零。单人退出集合恰为全体枢纽与初始背叛者的并集。初始背叛者是外围参与者时，恰有 $q+1$ 人退出。

**为何联盟无法获利。** 在任一构造中，对互不相交且满足 $D\ne\varnothing$ 的 $D,S$，总能找到一个含 $q$ 人的集合，其中所有未受无条件合作保护的成员都进入退出集合。在完全图构造中，取一个含背叛者的组。在枢纽构造中，取全体枢纽。记 $d=|D|$、$z=|S|$、$m=d+z$、$\ell=|L(D,S)|$。于是 $d\le\ell$ 且 $q\le\ell+z$。若 $m\ge q$，直接有 $m\ell\ge qd$。若 $m<q$，则

$$
m\ell\ge m(q-z)=qd+z(q-m)\ge qd.
$$

由 $rq\ge N$ 得 E1 的 TU 判据。这一证明允许联盟跨越任意多个组。

**R2. 隔离被替换的源码。** 假设对每个 $v$，$V\setminus A_v$ 中的参与者均没有把 $v$ 列为出邻居。则只要预算充分大，任意替换 $v$ 的程序后，$V\setminus A_v$ 中的每个人仍然出资。所需预算下界与替换程序无关。

*证明。* 在 B1 的完备性证明中，以 $V\setminus A_v$ 为自持集合。其中每人仍运行指定程序，所需配额在集合内部已经满足。根据隔离假设，这些程序的查询公式所计入的源码均为未改变的指定程序。因此证明预算估计与替换无关。两种构造中，这分别适用于未受故障影响的完全图块和仍在集合中的零配额参与者。表 1 中两个有向三角环的任意替换保证也由此得到。将常值背叛给出的上界与这一保证结合，即得 R1。$\square$

**R3. 边数下界与等号条件。** 在 R1 的收益假设下，取一个在规范预算时满足完全 TU 稳定性的可行设计。每个顶点都至少有 $q-1$ 个不同的前驱恰好要求全体邻居合作。因此

$$
|E|=\sum_{u\in V}|H_u|\ge N(q-1).
$$

若图无自环，且对每个 $v$ 都有 $|A_v|\le q$，则每个配额都等于相应的出度，每个 $|A_v|=q$，且 $u\to v$ 当且仅当 $u\ne v$ 且 $A_u=A_v$。在重新标号意义下，满足这些条件的设计恰好由彼此分离的双向全票 $q$ 元完全图组成。若无自环设计对所有联盟均满足可转移效用稳定性，并达到绝对保证 $N-q$，则常值背叛属于允许的故障，因而可用这一刻画。

*证明。* 对初始背叛者 $v$，称满足 $u\ne v$、$v\in H_u$ 且 $\tau_u=|H_u|$ 的顶点 $u$ 为**紧前驱**，即一旦 $v$ 背叛便不能达到配额的前驱。让 $v$ 背叛、所有紧前驱无条件出资。除 $v$ 以外，其余无人因失去 $v$ 而退出，故仅损失一名出资者。线性 TU 不等式迫使这个联盟至少含 $q$ 人。因此，每个顶点至少有 $q-1$ 个紧前驱。求和即得边数下界。

不设无条件合作者时，$v$ 的紧前驱第一轮就进入 $A_v$。若 $|A_v|\le q$，则这些紧前驱连同 $v$ 恰好用尽整个退出集合，且其大小为 $q$。由分组论证可知，一个顶点属于某个退出集合，当且仅当两个顶点的退出集合相同。因 $q\ge2$，每个 $u$ 都是本组另一顶点的紧前驱，故所有配额等于出度。图无自环时，边只能也必然连接同组的任意两个不同顶点。完全图构造给出反向结论，也达到边数下界。$\square$

## 5. 适用范围

**S1. 源码可见性。** 在有向三人环上，证明预算充分大时，仅将参与者 2 的指定程序换为常值背叛，就会使参与者 0 的行动反转。参与者 0 在两个配置中可见的自身源码和参与者 1 的源码均相同。因此，不存在一个只依赖这份单跳源码视图的函数，能对所有配置给出公共证明求值器在燃料为二时的行动。另一个区别见于不可整除的构造。将*声明的图*补成无自环完全有向图并保留配额，枢纽的邻居不变。无论邻居是谁，零配额者唯一的见证都是空集，其查询公式仍逐字为 $\top\lor\bot$。因此指定程序完全相同，任意指定替换之后的配置也相同。由定义可以推出，声明的图强连通时仍能达到该最优值。不可整除时所有最优解的分类、查询公式实际提及的依赖图的连通性，以及无自环且配额严格为正时能否取到最优值，仍是本文未解决的问题。

**S2. 证明长度与源码填充。** 预算限制的是推导长度，并未给出经典证明搜索的运行时间上界。对每个 $k\ge64$，可用长度为 $3k+1$ 且始终背叛的程序替换一名常值背叛者，使观察者的配额查询从成功变为失败。邻居行动不变，配额条件也仍为真，但所填充的源码使查询公式本身超过预算，故不可能有合格证明。完备性所需预算下界依赖于图，因为查询公式可能要枚举组合数量的见证。能验证证明长度开销的算术翻译仍有待完成。

**S3. 确定性与随机提交。** 本模型的每个纯程序配置都有唯一结果。允许在提交前随机抽取程序会扩大偏离范围。六人博弈中，即便指定程序配置是纯策略严格强均衡，仍可能有两名成员各自独立地以概率 $p$ 提交常值背叛，否则提交常值出资，两人的期望收益均严格增加。附录 C 给出图与计算。

## 附录 A. 完全图与环的比较

**A1. 线性博弈。** 以下每个设计分别使用该设计的规范预算。

- 若无自环完全图有 $N\ge2$ 个顶点，且全员采用全票配额，则一名常值背叛者会使所有未承诺无条件出资的人退出。若 $d>0$ 名背叛者与 $z$ 名无条件合作者共同偏离，则 $\ell=N-z$，且 $(d+z)(N-z)-Nd=z(N-d-z)\ge0$。当 $r\ge1$、$c>0$ 时，设计对所有 TU 联盟稳定。若 $N\ge3$ 且共同配额不超过 $N-2$，一人改用常值背叛后每个其他参与者仍能达到配额。此时 $|A_v|=1$，其余人都出资，故当 $0<r<N$、$c>0$ 时纳什条件失效。
- 对 $b\ge1$ 个彼此分离、长度为 $s\ge2$ 的有向环，取配额一，且 $N=bs$。常值背叛使本环恰好退出。当 $r,c>0$ 时，纳什与严格强均衡都等价于 $rs\ge N$。令背叛者的前驱无条件出资，可把退出人数限为一人。$2r<N$ 时，两名成员的总收益增加 $c(1-2r/N)$。$b=1$ 就是单个全局环。允许任意替换时，其余各环仍根据 R2 继续出资。
- 对彼此分离的双向全票 $s$ 元完全图，$s\ge2$，一人常值背叛使本组退出。若 $rs\ge N$ 且 $r,c>0$，在 R1 的联盟不等式中以 $s$ 代替 $q$，即可得到跨组联盟下的完全 TU 稳定性。未受故障影响的组在任意替换下仍由 R2 得到出资保证。这些结论与环和完全图的边数给出表 1 的六人各行。五人一行是 R1 的不可整除构造。

**A2. 门槛博弈。** 设 $N\ge2$、$1\le T<N$、$0<c<B$。每个设计分别使用自身的规范预算。全票完全图与邻域配额为一的有向环，出现一个背叛者就会使所有人退出，因此都是纳什均衡。在完全图中，出现背叛后若仍想保留公共收益，至少需要 $T$ 人无条件出资。所以恰在 $m\le T$ 时，能遏制弱阻挡和 TU 阻挡。在有向环中，一名背叛者与其无条件出资的前驱能保留 $N-1$ 人出资，足以保留公共收益。所以恰在 $m\le1$ 时，能遏制这两类阻挡。两种图上首次出现阻挡所需联盟人数分别为 $T+1$ 和 $2$。$T=0$ 时公共收益无条件发放，$N>0$ 的可行设计无法以这类指定程序配置实现全员出资的纳什均衡。$T=N$ 时，非空背叛者集合总会使公共收益消失，表 2 的所有判据都成立。

## 附录 B. 参与门槛与拓扑比较数据

**A3. 参与门槛。** 设 $1\le t\le N$，取有理数 $1<r<N$、$c>0$。由指定的 $t$ 人组成配额为一的有向环，$t=1$ 时使用自环。指定的环外参与者提交常值 $\mathrm D$。证明预算充分大时，这一混合配置有 $t$ 人出资，当且仅当 $rt\ge N$ 时构成纳什均衡。环内一人偏离并背叛，会使全环停止出资。环内偏离者若仍然出资，也不能增加出资总人数。环外一人偏离并出资，最多增加一名出资者，增加的公共收益 $rc/N$ 小于成本 $c$。若环外偏离者继续背叛，出资总人数仍不可能超过 $t$。

事实上，固定上述环外参与者为常值背叛，所有纯纳什配置中的最多出资人数在 $rt\ge N$ 时为 $t$，否则为零。任何纳什均衡中的出资者，都能用常值 $\mathrm D$ 保证自己的收益非负。因此其原收益非负至少需要 $N/r$ 人出资。$rt<N$ 时，这一下限不能满足，全员常值背叛给出零出资的均衡。$rt\ge N$ 时，上述混合配置实现 $t$ 人出资。

![不同环长和回报下的纳什稳定性](../figures/fig1_phase_transition.svg)

**图 1.** $N=12$ 时指定混合配置的纳什稳定性。取 $r=2,5/2,3,4$，首次达到纳什稳定的环长依次为 $6,5,4,3$。每列的指定混合配置都有 $t$ 人出资。[核验数据](../code/verification_report.json)

![五种图在一次常值背叛后的存续人数](../figures/fig2_resilience_pareto.svg)

**图 2.** 取 $N=12$、$r=3$，在**一次常值 D 替换**后，全局有向环、四人环、四人完全图、六人完全图和全体完全图在最坏情况下分别剩下 $0,8,8,6,0$ 人出资。五个配置都通过每个单人的纳什检验。完全图设计均满足 TU 稳定性，其中四人完全图达到八人的精确上界。[核验数据](../code/verification_report.json)

## 附录 C. 六人博弈中的独立随机提交

**A4. 随机偏离例。** 取 $N=6$、$r=2$，以及有理数 $c>0$。参与者 0 与 1 互相检查。参与者 2 检查 0 和 1，只需一人出资。参与者 3、4、5 各检查 2 及本三人组的另外两人，配额为三。删除 0 或 1 时，两者都会退出，继而 2 退出，最后三人组也退出。删除 2 时，只损失 2 与三人组。删除三人组中一人时，恰好损失整个三人组。因此单人退出集合的大小依次为 $(6,6,4,3,3,3)$。由 E1 可知，在规范预算下，指定的全员出资配置是纯策略严格强均衡。

只有参与者 0 与 1 随机提交，各自独立地以有理数概率 $0<p<1/4$ 提交常值背叛，否则提交常值出资。四种结果的退出集合分别为 $\varnothing,\{0\},\{1\},V$，因为两人中只要有人承诺无条件出资，参与者 2 就仍能达到配额。对任一联盟成员，只有自己背叛、只有对方背叛、双方都背叛时，收益变化分别为 $2c/3,-c/3,-c$。因此他获得的期望净收益为

$$
p(1-p)\frac{2c}{3}-(1-p)p\frac{c}{3}-p^2c=\frac{cp(1-4p)}{3}>0 .
$$

## 附录 D. 形式化对照表

表中用正文标签定位形式化声明，并将推论归到所依赖的结论下。演算细节与复现步骤见[技术报告](../companion/paper.md)。

| Label | Key hypotheses or scope | Lean declarations | Module path |
|---|---|---|---|
| §2 | Finite syntax and public profile | [`OSGT.NProg`](../lean/OpenSourceGames/NPlayerEngine.lean#L41), [`OSGT.Profile`](../lean/OpenSourceGames/NPlayerEngine.lean#L47), [`OSGT.neval`](../lean/OpenSourceGames/NPlayerEngine.lean#L201), [`OSGT.proofSearch`](../lean/OpenSourceGames/NPlayerEngine.lean#L191), [`OSGT.evaluatesTo_exists`](../lean/OpenSourceGames/NPlayerEngine.lean#L291), [`OSGT.evaluatesTo_unique`](../lean/OpenSourceGames/NPlayerEngine.lean#L295), [`OSGT.quorumGuard`](../lean/OpenSourceGames/NPlayerEngine.lean#L440), [`OSGT.quorumBot_isGraphLocal`](../lean/OpenSourceGames/NPlayerEngine.lean#L454) | [`lean/OpenSourceGames/NPlayerEngine.lean`](../lean/OpenSourceGames/NPlayerEngine.lean) |
| §2 | Directed graph and peeling | [`OSGT.DirGraph`](../lean/OpenSourceGames/TransparencyGraph.lean#L26), [`OSGT.shieldCollapse`](../lean/OpenSourceGames/TransparencyGraph.lean#L90), [`OSGT.shieldCollapse_fixed`](../lean/OpenSourceGames/TransparencyGraph.lean#L168), [`OSGT.shieldCore`](../lean/OpenSourceGames/TransparencyGraph.lean#L98), [`OSGT.subset_shieldCore_of_closed`](../lean/OpenSourceGames/TransparencyGraph.lean#L245) | [`lean/OpenSourceGames/TransparencyGraph.lean`](../lean/OpenSourceGames/TransparencyGraph.lean) |
| B1 | Any budget, seeds fail to contribute | [`OSGT.shieldCascade_no_playC`](../lean/OpenSourceGames/CoreEquivalence.lean#L36) | [`lean/OpenSourceGames/CoreEquivalence.lean`](../lean/OpenSourceGames/CoreEquivalence.lean) |
| B1 | One cutoff at fixed $G,	au$ | [`OSGT.graphSyntaxBound`](../lean/OpenSourceGames/CoreEquivalence.lean#L231), [`OSGT.shieldCore_completeness`](../lean/OpenSourceGames/CoreEquivalence.lean#L315), [`OSGT.theorem1_exact_core_equivalence`](../lean/OpenSourceGames/CoreEquivalence.lean#L565) | [`lean/OpenSourceGames/CoreEquivalence.lean`](../lean/OpenSourceGames/CoreEquivalence.lean) |
| B2 | Canonical budget, arbitrary coalition submissions | [`OSGT.CanonicalAt`](../lean/OpenSourceGames/Replacement.lean#L22), [`OSGT.constant_replacement`](../lean/OpenSourceGames/Replacement.lean#L67) | [`lean/OpenSourceGames/Replacement.lean`](../lean/OpenSourceGames/Replacement.lean) |
| B2 | Viability and outsider-monotone blocking | [`OSGT.MonotoneBlock`](../lean/OpenSourceGames/Replacement.lean#L120), [`OSGT.stable_iff_canonical`](../lean/OpenSourceGames/Replacement.lean#L124) | [`lean/OpenSourceGames/Replacement.lean`](../lean/OpenSourceGames/Replacement.lean) |
| E1 | Rational payoff definitions | [`OSGT.linearPGG`](../lean/OpenSourceGames/Payoffs.lean#L27), [`OSGT.thresholdPGG`](../lean/OpenSourceGames/Payoffs.lean#L52) | [`lean/OpenSourceGames/Payoffs.lean`](../lean/OpenSourceGames/Payoffs.lean) |
| E1 | Unilateral, strict, weak, and TU stability | [`OSGT.IsProgramNash`](../lean/OpenSourceGames/PublicGoods.lean#L22), [`OSGT.IsStrictStrongProgramEq`](../lean/OpenSourceGames/PublicGoods.lean#L30), [`OSGT.IsWeakMStrongProgramEq`](../lean/OpenSourceGames/PublicGoods.lean#L39), [`OSGT.IsTUMStrongProgramEq`](../lean/OpenSourceGames/PublicGoods.lean#L50) | [`lean/OpenSourceGames/PublicGoods.lean`](../lean/OpenSourceGames/PublicGoods.lean) |
| E1 | Canonical and viable, $N>0$, linear parameters | [`OSGT.linear_equilibria_iff`](../lean/OpenSourceGames/Equilibria.lean#L149), [`OSGT.linear_tu_iff`](../lean/OpenSourceGames/Equilibria.lean#L112), [`OSGT.linear_weak_iff`](../lean/OpenSourceGames/Equilibria.lean#L158) | [`lean/OpenSourceGames/Equilibria.lean`](../lean/OpenSourceGames/Equilibria.lean) |
| E1 | Canonical and viable, threshold parameters | [`OSGT.threshold_nash_strict_iff`](../lean/OpenSourceGames/Equilibria.lean#L206), [`OSGT.threshold_coalitions_iff`](../lean/OpenSourceGames/Equilibria.lean#L177) | [`lean/OpenSourceGames/Equilibria.lean`](../lean/OpenSourceGames/Equilibria.lean) |
| E1 | Payoff identities and blocking | [`OSGT.linear_payoffChange`](../lean/OpenSourceGames/PayoffAlgebra.lean#L40), [`OSGT.threshold_payoffChange`](../lean/OpenSourceGames/PayoffAlgebra.lean#L50) | [`lean/OpenSourceGames/PayoffAlgebra.lean`](../lean/OpenSourceGames/PayoffAlgebra.lean) |
| E2 / E1 | One cutoff, all admissible parameters and caps | [`OSGT.eventual_program_characterizations`](../lean/OpenSourceGames/MainResults.lean#L8), [`OSGT.eventual_strict_capped_characterizations`](../lean/OpenSourceGames/MainResults.lean#L57) | [`lean/OpenSourceGames/MainResults.lean`](../lean/OpenSourceGames/MainResults.lean) |
| R1 | $1<r<N$, $c>0$. Maximize over viable eventual Nash designs; $\exists G,\tau,K\,\forall k\ge K\,\forall v,p$. Exclude $v$. | [`OSGT.ByzantineSurvivalAtLeast`](../lean/OpenSourceGames/ExtremalByzantine.lean#L58), [`OSGT.extremal_byzantine_survival`](../lean/OpenSourceGames/ExtremalByzantine.lean#L105) | [`lean/OpenSourceGames/ExtremalByzantine.lean`](../lean/OpenSourceGames/ExtremalByzantine.lean) |
| R1 | Equal loss sizes, divisible and nondivisible constructions | [`OSGT.dvd_of_uniform_singleton_loss`](../lean/OpenSourceGames/Extremal.lean#L43), [`OSGT.modularClique_shieldCertificate`](../lean/OpenSourceGames/Extremal.lean#L103), [`OSGT.unanimityHub_shieldCertificate`](../lean/OpenSourceGames/Extremal.lean#L155), [`OSGT.unanimityHub_collapse_singleton`](../lean/OpenSourceGames/Extremal.lean#L161), [`OSGT.ShieldCertificate.linear_shield_inequality`](../lean/OpenSourceGames/Extremal.lean#L255) | [`lean/OpenSourceGames/Extremal.lean`](../lean/OpenSourceGames/Extremal.lean) |
| R2 | No singleton-core survivor has an edge to the fault | [`OSGT.SingletonFaultIsolated`](../lean/OpenSourceGames/ExtremalByzantine.lean#L7), [`OSGT.modularClique_fault_isolated`](../lean/OpenSourceGames/ExtremalByzantine.lean#L10), [`OSGT.unanimityHub_fault_isolated`](../lean/OpenSourceGames/ExtremalByzantine.lean#L20), [`OSGT.isolated_survives_arbitrary_code`](../lean/OpenSourceGames/ExtremalByzantine.lean#L63) | [`lean/OpenSourceGames/ExtremalByzantine.lean`](../lean/OpenSourceGames/ExtremalByzantine.lean) |
| R3 | Viability, $r>0$, full linear TU test | [`OSGT.tightPredecessors`](../lean/OpenSourceGames/Rigidity.lean#L11), [`OSGT.tight_predecessor_firewall`](../lean/OpenSourceGames/Rigidity.lean#L19), [`OSGT.tu_minimum_tight_indegree`](../lean/OpenSourceGames/Rigidity.lean#L54), [`OSGT.tu_minimum_edges`](../lean/OpenSourceGames/Rigidity.lean#L69) | [`lean/OpenSourceGames/Rigidity.lean`](../lean/OpenSourceGames/Rigidity.lean) |
| R3 | Full TU, canonical budget, loopless, $\lvert A_v\rvert\le q$ for all $v$ | [`OSGT.tu_optimal_graph_rigidity`](../lean/OpenSourceGames/Rigidity.lean#L99), [`OSGT.program_optimal_graph_rigidity`](../lean/OpenSourceGames/Rigidity.lean#L159) | [`lean/OpenSourceGames/Rigidity.lean`](../lean/OpenSourceGames/Rigidity.lean) |
| S1 | Same sources at distance at most one; complete declared graph deduction uses guard syntax | [`OSGT.SameOneHopView`](../lean/OpenSourceGames/Visibility.lean#L13), [`OSGT.threeCycle_same_view_opposite_actions`](../lean/OpenSourceGames/Visibility.lean#L18), [`OSGT.no_oneHop_factorization`](../lean/OpenSourceGames/Visibility.lean#L50) | [`lean/OpenSourceGames/Visibility.lean`](../lean/OpenSourceGames/Visibility.lean) |
| S1 | Definitions used for the declared graph deduction | [`OSGT.unanimityHubGraph`](../lean/OpenSourceGames/Extremal.lean#L116), [`OSGT.unanimityHubQuorum`](../lean/OpenSourceGames/Extremal.lean#L119) | [`lean/OpenSourceGames/Extremal.lean`](../lean/OpenSourceGames/Extremal.lean) |
| S2 | Oversize guard; padding witness for every $k\ge64$ | [`OSGT.overbudget_search_defaults`](../lean/OpenSourceGames/Visibility.lean#L63), [`OSGT.paddedDefector_size`](../lean/OpenSourceGames/Visibility.lean#L79), [`OSGT.padding_true_quorum_flips_action`](../lean/OpenSourceGames/Visibility.lean#L126) | [`lean/OpenSourceGames/Visibility.lean`](../lean/OpenSourceGames/Visibility.lean) |
| S3 / A4 | Canonical budget, $N=6$, $r=2$, $c>0$, $0<p<1/4$ | [`OSGT.MixedExample.graph`](../lean/OpenSourceGames/Mixed.lean#L7), [`OSGT.MixedExample.quorum`](../lean/OpenSourceGames/Mixed.lean#L12), [`OSGT.MixedExample.four_outcomes`](../lean/OpenSourceGames/Mixed.lean#L33), [`OSGT.MixedExample.expected_gain`](../lean/OpenSourceGames/Mixed.lean#L51), [`OSGT.MixedExample.pure_strong_and_mixed_improvement`](../lean/OpenSourceGames/Mixed.lean#L61) | [`lean/OpenSourceGames/Mixed.lean`](../lean/OpenSourceGames/Mixed.lean) |
| Table 1 / A1 | Canonical for each linear complete design | [`OSGT.linear_complete_unanimity`](../lean/OpenSourceGames/TopologicalEquilibria.lean#L107), [`OSGT.linear_complete_fault_tolerant`](../lean/OpenSourceGames/TopologicalEquilibria.lean#L137) | [`lean/OpenSourceGames/TopologicalEquilibria.lean`](../lean/OpenSourceGames/TopologicalEquilibria.lean) |
| Table 1 / A1 | Directed cycles, $b\ge1$, $s\ge2$ | [`OSGT.modularCycleGraph_outDegree`](../lean/OpenSourceGames/ModularTopology.lean#L51), [`OSGT.modularCycle_fault_outcome`](../lean/OpenSourceGames/ModularTopology.lean#L135), [`OSGT.modularCycle_program_equilibria`](../lean/OpenSourceGames/ModularTopology.lean#L160) | [`lean/OpenSourceGames/ModularTopology.lean`](../lean/OpenSourceGames/ModularTopology.lean) |
| Table 1 / Fig. 2 | Clique and hub counts use the graph definitions | [`OSGT.completeGraph_outDegree`](../lean/OpenSourceGames/TransparencyGraph.lean#L322), [`OSGT.modularCliqueGraph_outDegree`](../lean/OpenSourceGames/TransparencyGraph.lean#L554), [`OSGT.completeGraph_unanimity_shieldCollapse`](../lean/OpenSourceGames/TransparencyGraph.lean#L329), [`OSGT.modularCliqueGraph_collapse_singleton`](../lean/OpenSourceGames/TransparencyGraph.lean#L563) | [`lean/OpenSourceGames/TransparencyGraph.lean`](../lean/OpenSourceGames/TransparencyGraph.lean) |
| Table 1 / Fig. 2 | Clique loss and TU certificate | [`OSGT.modularClique_shieldCertificate`](../lean/OpenSourceGames/Extremal.lean#L103) | [`lean/OpenSourceGames/Extremal.lean`](../lean/OpenSourceGames/Extremal.lean) |
| A2 | Separate canonical budgets, $N\ge2$, $1\le T<N$, $0<c<B$ | [`OSGT.threshold_complete_separation`](../lean/OpenSourceGames/TopologicalEquilibria.lean#L64), [`OSGT.threshold_cycle_separation`](../lean/OpenSourceGames/TopologicalEquilibria.lean#L73) | [`lean/OpenSourceGames/TopologicalEquilibria.lean`](../lean/OpenSourceGames/TopologicalEquilibria.lean) |
| A3 / Fig. 1 | $1\le t\le N$, $1<r<N$, $c>0$, outsiders fixed to constant D | [`OSGT.hybrid_evaluates`](../lean/OpenSourceGames/Hybrid.lean#L61), [`OSGT.hybrid_nash_iff`](../lean/OpenSourceGames/Hybrid.lean#L127), [`OSGT.nash_cooperator_participation`](../lean/OpenSourceGames/Hybrid.lean#L51), [`OSGT.constant_defection_nash`](../lean/OpenSourceGames/Hybrid.lean#L193), [`OSGT.max_equilibrium_participation`](../lean/OpenSourceGames/Hybrid.lean#L221) | [`lean/OpenSourceGames/Hybrid.lean`](../lean/OpenSourceGames/Hybrid.lean) |

## 人工智能辅助与验证说明

本研究与文稿撰写过程中借助了大语言模型的辅助，各模型在不同阶段的分工如下：

- **Gemini 4 Neon** 协助完成了初期选题凝练、文献调研、初步建模与 Python 原型验证，以及工作流协调。
- **GPT-6.2 Astra** 协助完成了数学探索、整除性惩罚与最优设计图刚性结论的推导、端到端 Lean 4 形式化、独立运行检查套件的编写，以及对形式化代码与手稿初稿的独立只读审计。
- **GPT-6.2 Sol** 协助完成了论文结构修订、中英双语表述润色、LaTeX 排版以及发布一致性检查。

本项目中 Lean 形式化库（共 22 个项目文件、180 条具名定理与引理、676 个受审导出声明）的全部数学结论均由确定性的 Lean 4.28.0 内核独立检验通过，不含任何 `sorry` 占位符与自定义公理，仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`），并辅以独立的 Python 运行检查及一份 57 行具体证明证书的 Lean 内核重放检验。作者 **Jiao Haonan** 已审阅全部工作，并对全文所有数学主张、论述框架与发表内容负全部责任。

## 参考文献

G. J. Baxter, S. N. Dorogovtsev, A. V. Goltsev, and J. F. F. Mendes (2011). [Heterogeneous-$k$-core versus bootstrap percolation on complex networks](https://doi.org/10.1103/PhysRevE.83.051134). Physical Review E 83, 051134.

Kshipra Bhawalkar, Jon Kleinberg, Kevin Lewi, Tim Roughgarden, and Aneesh Sharma (2012). [Preventing Unraveling in Social Networks: The Anchored $k$-Core Problem](https://doi.org/10.1007/978-3-642-31585-5_40). Automata, Languages, and Programming (ICALP 2012), Part II 7392, 440–451.

Spiros Bougheas (2022). [Contagion in Networks: Stability and Efficiency](https://doi.org/10.1016/j.mathsocsci.2021.10.006). Mathematical Social Sciences 115, 64–77.

Rajesh Chitnis, Fedor V. Fomin, and Petr A. Golovach (2013). [Parameterized Complexity of the Anchored $k$-Core Problem for Directed Graphs](https://arxiv.org/abs/1304.5870). IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2013) 24, 79–90.

Emery Cooper, Caspar Oesterheld, and Vincent Conitzer (2024). [Characterising Simulation-Based Program Equilibria](https://arxiv.org/abs/2412.14570). arXiv:2412.14570. [AAAI 2025 version](https://ojs.aaai.org/index.php/AAAI/article/view/33501).

Andrew Critch (2019). [A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust Cooperation Criterion for Open-Source Game Theory](https://doi.org/10.1017/jsl.2017.42). The Journal of Symbolic Logic 84(4), 1368–1381.

Andrew Critch, Michael Dennis, and Stuart Russell (2022). [Cooperative and Uncooperative Institution Designs: Surprises and Problems in Open-Source Game Theory](https://arxiv.org/abs/2208.07006). arXiv:2208.07006.

Colomban Duclaux, Riccardo Formenti, Pepijn Cobben, Terry Jingchen Zhang, Bernhard Schölkopf, and Zhijing Jin (2026). [Formalization, Transparency, and Collusion in Open-Source Game Theory](https://arxiv.org/abs/2611.33193). arXiv:2611.33193. [Upstream repository](https://github.com/ColombanD/open-source-game-theory).

A. V. Goltsev, S. N. Dorogovtsev, and J. F. F. Mendes (2006). [$k$-core (bootstrap) percolation on complex networks: Critical phenomena and nonlocal effects](https://doi.org/10.1103/PhysRevE.73.056101). Physical Review E 73, 056101.

Jobst Heitzig (2025). [Provision of Public Goods via Unilateral but Mutually Conditional Commitments — Mechanism, Equilibria, and Learning](https://doi.org/10.3390/g16060058). Games 16(6), 58.

Michael Kosfeld, Akira Okada, and Arno Riedl (2009). [Institution Formation in Public Goods Games](https://doi.org/10.1257/aer.99.4.1335). American Economic Review 99(4), 1335–1355.

Alastair Langtry, Sarah Taylor, and Yifan Zhang (2024). [Network Threshold Games](https://arxiv.org/abs/2406.04540). arXiv:2406.04540.

Dov Monderer and Moshe Tennenholtz (2006). [Strong Mediated Equilibrium](https://cdn.aaai.org/AAAI/2006/AAAI06-110.pdf). Proceedings of the Twenty-First National Conference on Artificial Intelligence (AAAI 2006), 691–696.

Caspar Oesterheld (2019). [Robust Program Equilibrium](https://doi.org/10.1007/s11238-018-9679-3). Theory and Decision 86, 143–159.

Andreas Reischmann and Joerg Oechssler (2018). [The Binary Conditional Contribution Mechanism for Public Good Provision in Dynamic Settings — Theory and Experimental Evidence](https://doi.org/10.1016/j.jpubeco.2018.02.009). Journal of Public Economics 159, 104–115.

Moshe Tennenholtz (2004). [Program Equilibrium](https://doi.org/10.1016/j.geb.2004.02.002). Games and Economic Behavior 49(2), 363–373.
