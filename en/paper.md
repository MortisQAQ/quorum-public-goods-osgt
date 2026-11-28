# Coalition Stability and Fault Resilience in Multiplayer Open-Source Game Theory: Exact Bounds, Rigidity, and Lean 4 Formalization

Jiao Haonan · Unpublished research manuscript, 2026

## Abstract

Each player contributes to a public good when a public proof system can establish that enough designated neighbors will contribute. A designer wants one withdrawal to cost enough to deter defection, while keeping as many other players as possible contributing after a fault. For $N$ players, rational return $1<r<N$, and positive rational contribution cost, put $q=\lceil N/r\rceil$. Among viable designs that sustain full contribution in Nash equilibrium at all sufficiently large proof budgets, the maximum number of other contributors guaranteed after one arbitrary program replacement is $N-q$ if $q$ divides $N$, and $N-q-1$ otherwise. Both guarantees can be attained with stability against all pure coalitions that can transfer utility. A loopless design with that stability attains $N-q$ only by partitioning the players into unanimous groups of size $q$, with every pair in a group checking one another. For the payoffs studied here, testing stability of the designated full-contribution profile therefore reduces to testing finitely many constant submissions.

## Three main results at a glance

1. **The optimum.** Divisibility by $q$ is worth one additional surviving contributor. The faulty player is excluded from the count even if its replacement program contributes.
2. **The equality case.** Full transferable-utility (TU) stability needs at least $N(q-1)$ directed edges. At the absolute survival bound, the loopless TU-stable designs are exactly the disjoint bidirected unanimity $q$-cliques.
3. **Why programs reduce to graphs.** Record a coalition's realized actions, then replace all its submissions simultaneously by constants returning those actions. At a budget that realizes every constant intervention exactly, coalition actions are preserved and outside cooperation can only increase. This gives a finite test whenever increased outside cooperation preserves a blocking deviation.

## 1. The design problem

Take return $r=2$ and contribution cost $c=1$. Both six and five players give $q=3$. The survival column in Table 1 takes the minimum over the replaced vertex and **every** replacement program, at all sufficiently large budgets for the given design. Nash and full TU stability refer to the designated profile at full contribution. In a unanimity group each player requires every other member to contribute.

**Table 1. Two populations with the same deterrence requirement.**

| Population and design | Directed edges | Guaranteed survivors | Nash | Full TU |
|---|---:|---:|---|---|
| Six, unanimity clique $K_6$ | 30 | 0 | Yes | Yes |
| Six, directed cycle $C_6$ | 6 | 0 | Yes | No |
| Six, two directed triangles $C_3^{\sqcup 2}$ | 6 | 3 | Yes | No |
| Six, two bidirected unanimity triangles $K_3^{\sqcup 2}$ | 12 | 3 | Yes | Yes |
| Five, three unanimity hubs and two zero-quota players | 12 | 1 | Yes | Yes |

**A fault in a triangle.** In either two-triangle design, a constant defector brings down its own triangle. The other triangle never checks that source and keeps contributing even if the replacement has arbitrarily long code. The incentives differ. In a directed triangle, the predecessor of a defector can commit to contribute unconditionally. This pair contains the loss to one contributor. It saves one unit of cost and loses $2r/N=2/3$ in total public benefit, gaining $1/3$ with transfers.

**A fault among five players.** Each of the three hubs checks all four other players. The two zero-quota players check nobody. A hub fault leaves at least both zero-quota players contributing. A fault at a zero-quota player leaves at least the other one. Constant defection attains both minima.

Why can no five-player design guarantee two survivors? Nash requires every single defection to cost at least three contributions, counting the defector. A guarantee of two survivors would then force the loss from each defection to be exactly three. If the cascade from $v$ reaches $x$, starting with $x$ can affect only vertices already in that cascade. Equal sizes force the two loss sets to coincide. The distinct loss sets would partition five players into triples. Section 4 turns this observation into the sharp bound and shows why coalitions force entire cliques when equality is attained.

Conditional-contribution mechanisms already select a greatest compatible contribution level or action vector [Reischmann and Oechssler (2018)](https://doi.org/10.1016/j.jpubeco.2018.02.009) · [Heitzig (2025)](https://doi.org/10.3390/g16060058). Anchored and heterogeneous cores supply the pruning perspective [Bhawalkar et al. (2012)](https://doi.org/10.1007/978-3-642-31585-5_40) · [Chitnis et al. (2013)](https://arxiv.org/abs/1304.5870) · [Baxter et al. (2011)](https://doi.org/10.1103/PhysRevE.83.051134) · [Goltsev et al. (2006)](https://doi.org/10.1103/PhysRevE.73.056101). In network threshold games, thresholds govern best responses. Here they determine the submitted programs, while the payoff depends on global contribution [Langtry et al. (2024)](https://arxiv.org/abs/2406.04540). Program equilibrium, including proof-based and simulation-based approaches, supplies the strategic setting [Tennenholtz (2004)](https://doi.org/10.1016/j.geb.2004.02.002) · [Critch (2019)](https://doi.org/10.1017/jsl.2017.42) · [Critch et al. (2022)](https://arxiv.org/abs/2208.07006) · [Oesterheld (2019)](https://doi.org/10.1007/s11238-018-9679-3) · [Cooper et al. (2024)](https://arxiv.org/abs/2412.14570). We implement the greatest feasible contributor set using the bounded-modal rule interface of Duclaux et al. [Duclaux et al. (2026)](https://arxiv.org/abs/2611.33193). Our design problem combines arbitrary program deviations, tests for coalitions, and sharp survival after a fault. Related work studies mediated coalition stability, the viability of public-good institutions, and clique structure under contagion in network formation [Monderer and Tennenholtz (2006)](https://cdn.aaai.org/AAAI/2006/AAAI06-110.pdf) · [Kosfeld et al. (2009)](https://doi.org/10.1257/aer.99.4.1335) · [Bougheas (2022)](https://doi.org/10.1016/j.mathsocsci.2021.10.006).

## 2. From submissions to a loss set

Each vertex $i$ submits a finite deterministic program. The submissions together form a profile $\pi$. The public prover decides whether a formula has a derivation within its specified transcript budget, using the entire profile. A submitted program may be a constant, a proof search with two continuations, or a conditional on a subprogram's action. Every program has a unique action relative to the prover. A deviation replaces the selected submissions before any actions are evaluated.

An edge $i\to j$ means that $i$ checks whether $j$ contributes. Thus loss propagates toward predecessors. Write $H_i$ for the out-neighbors of $i$, and $\tau_i$ for its quota. The designated program plays $\mathrm C$ if it can prove within $k$ that at least $\tau_i$ distinct neighbors play $\mathrm C$, and plays $\mathrm D$ otherwise. Its guard is a disjunction of conjunctions, one for each quota-sized witness subset in the ordered neighbor list. A design is **viable** if $\tau_i\le |H_i|$ for every $i$. Zero quotas and self-loops are allowed unless specified otherwise. The edge set restricts the atoms in the designated guards.

Fix disjoint initial defectors $D$ and unconditional cooperators $S$. Starting from $X_0=D$, peel away players who can no longer meet their quota. Exempt the shields in $S$:

$$
X_{t+1}=X_t\cup\{u\notin S:\ |H_u\setminus X_t|<\tau_u\},\qquad L(D,S)=X_N .
$$

The increasing sequence stabilizes by step $N$. The complement is the greatest supported set avoiding $D$, with quota constraints waived at $S$. Write $A_v=L(\{v\},\varnothing)$. Call a budget **canonical** for the design if, for every disjoint $D,S$, playing constant $\mathrm D$ on $D$, constant $\mathrm C$ on $S$ and the designated quorum programs elsewhere yields precisely $L(D,S)$ as its defector set.

**B1. Core realization.** For a fixed design, every sufficiently large budget is canonical. At every budget, the following one-sided result also holds: if the initial defectors all fail to contribute and the players outside $D\cup S$ run the designated programs, every vertex in $L(D,S)$ fails to contribute. The source programs on $S$ are unrestricted in this one-sided statement.

*Proof.* Induct on the peeling rounds. Any new vertex has too few neighbors still capable of contributing. Soundness excludes a proof of its guard, so the program defaults to defection.

For the converse with constant interventions, let $U=V\setminus L(D,S)$ and let $\Phi$ be the conjunction asserting that all of $U$ contributes. For each honest $w\in U$, choose $\tau_w$ neighbors in $U$. Project their action atoms from $\Phi$, conjoin them, and inject that witness into the disjunction forming the guard $G_w$. At fixed graph and quotas, the number of lines used and the raw formula sizes apart from budget numerals are bounded independently of $k,D,S$. Every source charged by those atoms is either a constant or an honest program of size $O_{G,\tau}(1+\log k)$. This constructs proofs of $\Phi\to G_w$ of length $O_{G,\tau}(1+\log k)$.

Set $f=\lfloor k/2\rfloor$. Internalize each proof, use bounded modal distribution and weaken the guard budget to $k$. The resulting implication $\Box_f\Phi\to\Box_kG_w$ composes with the search's success rule. For a shield, its constant branch directly gives $\Box_f\Phi\to\mathrm{plays}(w,\mathrm C)$. Conjoining these legs constructs a proof of $\Box_f\Phi\to\Phi$ of length $O_{G,\tau}(1+\log k)$, including the sizes of the modal numerals. For large $k$, bounded Löb gives a derivation of $\Phi$ costing at most $\lfloor k/4\rfloor$. Applying the already constructed $\Phi\to G_w$ then proves each honest guard within $k$, including the final line cost. All bounds are uniform over $D,S$ for the fixed design. The companion gives the explicit coefficients and inequalities. $\square$

**B2. Simultaneous constant replacement.** At any canonical budget, let a coalition $C$ submit arbitrary programs of this language, and record the resulting action vector $a$. Let $D=\{i\in C:a_i=\mathrm D\}$ and $S=C\setminus D$. Simultaneously replace their submissions by the corresponding constant programs. The new loss set is $L(D,S)$, which is contained in the original defector set, and the action of each member of $C$ agrees with $a$.

*Proof.* In the original outcome the members of $D$ defect. Apply the one-sided part of B1, treating $S$ as exempt from peeling. In the constant profile, canonicity gives exactly $L(D,S)$. The seed vertices remain in the loss set and shields remain outside. This comparison uses two whole profiles. No premise requires a derivation in the original profile to persist after source replacement. $\square$

In a viable design, no peeling occurs without seeds. Thus the designated profile evaluates to full contribution at any canonical budget. Fix any family of coalitions and any blocking predicate at that baseline which remains true when outsiders switch to contribution with member actions held fixed. By B2 every arbitrary block has a constant block. Constants are themselves allowed submissions, so testing only constant interventions is equivalent to testing all pure deviations for that predicate.

## 3. How much loss deters a deviation?

In the linear game an initial contributor who defects and triggers loss $A_v$ gains

$$
c-\frac{rc}{N}|A_v|.
$$

The player saves its contribution cost $c$, but loses its share of the lost public good. In a constant coalition intervention with defector subset $D\subseteq C$ and shields $S=C\setminus D$, write $\ell=|L(D,S)|$. The aggregate gain of the coalition is

$$
c|D|-\frac{rc}{N}|C|\ell .
$$

In the threshold game each player receives $B$ if at least $T$ players contribute. A contributor pays $c$ in either game. The linear public benefit is $rc/N$ times the number of contributors. The threshold reward disappears after a loss of size $\ell$ exactly when $T+\ell>N$.

A unilateral block makes its deviator strictly better off. A **strict** coalition block improves every member strictly. A **weak** block improves at least one member strictly and makes none worse off. With unrestricted transfers within a coalition, a **TU** block increases the sum of member payoffs. A cap $m$ allows nonempty coalitions of size at most $m$. At $m=0$ all capped stability tests impose no blocking constraints on an evaluated baseline.

**E1. Equilibrium characterizations.** Let $N>0$. Fix a viable design and **any canonical budget for that design**. Table 2 gives the criteria for stability of the designated profile at full contribution. Linear payoff parameters $r,c>0$ and threshold payoff parameters $0<c<B$ are rational, and $T\in\{0,\ldots,N\}$. In cartel tests use every nonempty $C$ of size at most $m$ and every nonempty $D\subseteq C$.

**Table 2. Exact tests at a canonical budget.**

| Payoff | Stability and cap | Criterion |
|---|---|---|
| Linear | Nash, strict-strong, or strict or weak stability with $m\ge1$ | $r\lvert A_v\rvert\ge N$ for every $v$ |
| Linear | TU with cap $m$ | $\lvert C\rvert r\lvert L(D,C\setminus D)\rvert\ge N\lvert D\rvert$ for every such pair $C,D$ |
| Threshold | Nash, strict-strong, or strict stability with $m\ge1$ | $T+\lvert A_v\rvert>N$ for every $v$ |
| Threshold | Weak or TU with cap $m$ | $T+\lvert L(D,C\setminus D)\rvert>N$ for every such pair $C,D$ |

*Proof.* In both games each member's payoff is nondecreasing in outside contributions when member actions are fixed. Apply B2. A constant intervention with $D=\varnothing$ leaves full contribution. If the linear game has positive losses, any member still contributing loses strictly. A strict or weak block therefore requires all members to defect. Its unshielded loss contains $A_v$ for each defecting member $v$, so the singleton condition rules out such a block. If the condition fails, a singleton blocks. The sum of gains gives the linear TU row, including equality.

In the threshold game, losing the reward costs every member $B$, more than any saving. If the reward survives, the defectors gain $c$ and the shields break even. This gives the weak and TU tests. A strict block requires every member to defect and the reward to survive. Containment of singleton losses gives the strict test, and a failed singleton test gives a block. $\square$

**E2. Joint eventual version.** For fixed $G,\tau$, one cutoff works for all larger budgets, all admissible payoff parameters in both games, and all indicated caps. Take the cutoff in B1 and apply E1.

## 4. Optimal resilience and rigidity

**R1. Sharp resilience against arbitrary replacement.** Assume rational $1<r<N$ and $c>0$. Put $q=\lceil N/r\rceil$. A viable design guarantees $s$ if there exists a cutoff $K$ such that for every $k\ge K$ the designated profile sustains full contribution in Nash equilibrium, and for every vertex $v$ and every replacement program at $v$ at least $s$ vertices other than $v$ contribute. The maximum guarantee is

$$
s^*(N,r)=
\begin{cases}
N-q,&q\mid N,\\
N-q-1,&q\nmid N .
\end{cases}
$$

Each value is attained by a design with full TU stability at all sufficiently large budgets. The replacement can depend on $k$, can have arbitrary finite source length, and can itself contribute.

**The upper bound.** Take a budget above both the design's guarantee cutoff and the canonicity cutoff. Constant defection is an admissible replacement, so $N-|A_v|$ bounds the guarantee from above for each $v$. E1 gives $|A_v|\ge q$. If the guarantee is $N-q$, all $|A_v|=q$. When $x\in A_v$, the stable set $A_v$ contains the seed $x$, so $A_x\subseteq A_v$. Equal cardinalities give equality. Conversely $A_x=A_v$ implies $x\in A_v$ by extensivity. The fibers of $v\mapsto A_v$ partition $V$ into $q$-element blocks. If $q$ does not divide $N$, some singleton loss is at least $q+1$.

**Two constructions.** When $q$ divides $N$, use disjoint $q$-cliques, with both arcs between each pair of distinct vertices in a block and quota $q-1$. Constant defection removes its block. Otherwise, choose $q$ hubs, each with quota $N-1$ and checking every other vertex. The remaining vertices have no outgoing edges and quota zero. The singleton loss is exactly the union of the hubs and the seed. A peripheral seed realizes $q+1$ losses.

**Why cartels cannot gain.** In either construction, given disjoint $D,S$ with $D\ne\varnothing$, all unshielded members of some $q$-set are lost. In the clique design take a block hit by a defector. In the hub design take the hubs. Put $d=|D|$, $z=|S|$, $m=d+z$, and $\ell=|L(D,S)|$. Then $d\le\ell$ and $q\le\ell+z$. If $m\ge q$, then $m\ell\ge qd$. If $m<q$, then

$$
m\ell\ge m(q-z)=qd+z(q-m)\ge qd.
$$

Since $rq\ge N$, the TU test in E1 follows. This argument permits coalitions spanning any number of blocks.

**R2. Isolation from a replaced source.** Suppose no vertex in $V\setminus A_v$ has $v$ among its declared out-neighbors, for any $v$. Then every member of $V\setminus A_v$ contributes after any replacement at $v$, uniformly at sufficiently large budgets.

*Proof.* Use $V\setminus A_v$ as the supported set in the completeness argument of B1. Its members still run the designated programs. Its quotas are supported within the set, and every source charged by any of its guards is an unchanged honest program, by the isolation hypothesis. Thus the budget estimate is independent of the replacement. This argument applies to the unaffected blocks and to the surviving zero-quota vertices, respectively, in the two constructions. It also establishes the arbitrary-code guarantee for the two directed triangles of Table 1. The upper bound from constant defection and this lower bound prove R1. $\square$

**R3. Edge lower bound and equality case.** Under the payoff assumptions of R1, consider a viable fully TU-stable design at a canonical budget. Each vertex has at least $q-1$ distinct predecessors whose quota requires every neighbor to contribute. Consequently

$$
|E|=\sum_{u\in V}|H_u|\ge N(q-1).
$$

If the graph is loopless and $|A_v|\le q$ for every $v$, every quota is unanimity, all $|A_v|=q$, and $u\to v$ holds exactly when $u\ne v$ and $A_u=A_v$. The designs satisfying these hypotheses are precisely disjoint bidirected unanimity $q$-cliques up to relabeling. This applies to a loopless fully TU-stable design attaining the absolute guarantee $N-q$, because constant defection is among the allowed faults.

*Proof.* For a seed $v$, call a vertex $u\ne v$ a *tight predecessor* if $v\in H_u$ and $\tau_u=|H_u|$. Shield all these predecessors and defect at $v$. Every remaining vertex has enough neighbors after removing $v$, so the loss is one. The linear TU inequality forces this cartel to have size at least $q$. This yields the predecessor bound, and summing gives the edge bound.

Without shielding, the tight predecessors of $v$ enter $A_v$ in the first round. If $|A_v|\le q$, they and $v$ exhaust the closure, with equality in size. The partition argument shows that membership in a closure is equivalent to equality of closures. Since $q\ge2$, every $u$ belongs to the closure of another vertex in its block. Thus every vertex is tight. Looplessness then forces edges to follow the predecessor identity, exactly the distinct pairs in each block. The clique construction proves the converse and attains equality in the edge count. $\square$

## 5. Scope

**S1. Source access.** On the directed three-cycle, changing only player 2's source from the designated program to constant defection reverses player 0's action at sufficiently large budgets. Player 0 sees its own and player 1's source in either case. Hence no function of that one-hop source view can agree with the public-profile evaluator at fuel two on all profiles. Also, in the nondivisible construction one may complete the *declared* graph and keep the quotas. Hub neighborhoods are unchanged, and a zero-quota player has a single empty witness irrespective of its neighbors, so its guard remains literally $\top\lor\bot$. The assigned programs, and all profiles after any specified replacement, are identical. This deduction from the definitions gives a strongly connected declared graph. The nondivisible optimizer classification, connectivity of the actual guard-mention graph, and attainment with strictly positive quotas on loopless graphs remain open here.

**S2. Proof length and padding.** The budget bounds derivation length. It gives no runtime promise for the classical proof search. For every $k\ge64$, a source of size $3k+1$ that always defects can flip a flat quorum search by replacing a constant defector. The neighbors' actions are unchanged and the quorum is true. The padded source raises the guard's own size above the budget, so no proof fits. The completeness cutoff depends on the graph, whose guards may list combinatorially many witnesses. An arithmetic translation with verified proof-length overhead remains open.

**S3. Determinism and lotteries.** Every pure submission in this model has a unique outcome. An external lottery changes the deviation space. Two members of a six-player coalition can independently submit constant defection with probability $p$ and constant contribution otherwise, improving each member's expected payoff even at a pure strict-strong equilibrium. Appendix C computes the gain and specifies the design.

## Appendix A. Clique and cycle comparisons

**A1. Linear games.** For each design below, take a budget canonical for that design.

- For a loopless complete unanimity graph with $N\ge2$, a constant defector brings down all unshielded vertices. If $d>0$ defectors and $z$ shields deviate, then $\ell=N-z$ and $(d+z)(N-z)-Nd=z(N-d-z)\ge0$. Full TU stability follows for $r\ge1$ and $c>0$. If $N\ge3$ and the uniform quota is at most $N-2$, every other player still meets its quota after one constant defection. Then $|A_v|=1$, the others all contribute, and Nash fails for $0<r<N$, $c>0$.
- On $b\ge1$ disjoint directed $s$-cycles with $s\ge2$, quota one, and $N=bs$, a constant fault loses exactly its cycle. For $r,c>0$, Nash and strict-strong stability each hold iff $rs\ge N$. Shielding the predecessor of one defector limits loss to one, and the pair gains $c(1-2r/N)$ in total when $2r<N$. The case $b=1$ is the global cycle. With an arbitrary replacement, the other cycles stay contributing by R2.
- For disjoint bidirected unanimity $s$-cliques with $s\ge2$, a constant fault loses its block. If $rs\ge N$ with $r,c>0$, the shield-certificate argument of R1 with $s$ in place of $q$ proves full TU stability even for cartels crossing blocks. R2 controls arbitrary replacements elsewhere. These specializations and the clique and cycle edge counts yield the six-player rows in Table 1. The five-player hub row is the nondivisible construction in R1.

**A2. Threshold games.** Let $N\ge2$, $1\le T<N$ and $0<c<B$. For each design use a budget canonical for that design. The complete unanimity graph and directed quota-one cycle are both Nash because a single defection removes everyone. On the complete graph the reward survives a nonempty defector set only if at least $T$ shields commit to contribute. Thus precisely caps $m\le T$ deter weak and TU blocks. On a directed cycle a defector and its shielded predecessor preserve $N-1$ contributions, enough for the reward, so precisely caps $m\le1$ deter weak and TU blocks. The first blocking sizes are $T+1$ and $2$. At $T=0$ the reward is unconditional and no viable full-contribution Nash profile of this designated form exists for $N>0$. At $T=N$, any nonempty defecting set destroys the reward, so all four tests in Table 2 hold.

## Appendix B. Participation and topology data

**A3. Participation cutoff.** Let $1\le t\le N$ and take rational $1<r<N$, $c>0$. The designated $t$ vertices form a quota-one directed cycle, using a self-loop at $t=1$. Designated outsiders submit constant $\mathrm D$. At every sufficiently large budget the hybrid produces $t$ contributors and is Nash iff $rt\ge N$. For a cycle member who deviates and defects, all cycle contributions disappear. A cycle member who still contributes cannot increase the count. An outsider's unilateral contribution adds at most one, and its public benefit $rc/N$ is less than $c$. Continued defection by an outsider cannot increase the total contribution above $t$.

In fact the maximum number of contributors over all pure Nash profiles with the outsiders fixed to constant defection is $t$ for $rt\ge N$ and zero otherwise. In any Nash profile, a contributing player could guarantee a nonnegative payoff by submitting constant $\mathrm D$. Its original payoff therefore requires at least $N/r$ contributors. If $rt<N$ that requirement is impossible, and all-constant defection attains zero. If $rt\ge N$, the hybrid attains $t$.

![Nash status by designated cycle size and return](../figures/fig1_phase_transition.svg)

**Figure 1.** Nash stability of the designated hybrid for $N=12$. For $r=2,5/2,3,4$, the first stable cycle sizes are $6,5,4,3$, respectively. The designated hybrid has $t$ contributors in every column. [Verified data](../code/verification_report.json)

![Survival after constant defection on five graphs](../figures/fig2_resilience_pareto.svg)

**Figure 2.** At $N=12$, $r=3$, the global directed cycle, four-cycles, four-cliques, six-cliques, and the complete graph have worst-case survival $0,8,8,6,0$, respectively, after **one constant D replacement**. All five pass every singleton Nash test. TU stability holds for the clique designs. The four-cliques attain the sharp upper bound of eight. [Verified data](../code/verification_report.json)

## Appendix C. Independent submissions in the six-player example

**A4. Lottery witness.** Set $N=6$, $r=2$, and rational $c>0$. Players 0 and 1 check one another. Player 2 checks 0 and 1 and needs only one. Players 3, 4, and 5 each check player 2 and both other members of their triple, with quota three. Deleting 0 or 1 loses both, then 2, then the triple. Deleting 2 loses it and the triple. Deleting a triple member loses exactly that triple. The singleton loss sizes are $(6,6,4,3,3,3)$. By E1 the all-quorum profile is pure strict-strong at a canonical budget.

Only players 0 and 1 randomize, independently submitting constant defection with rational probability $0<p<1/4$ and constant contribution otherwise. Their four draws produce losses $\varnothing,\{0\},\{1\},V$, since an unconditional cooperator in the pair holds player 2 in the core. A member's gains when it alone defects, when its partner alone defects, and when both defect are $2c/3,-c/3,-c$, respectively. Its expected gain is

$$
p(1-p)\frac{2c}{3}-(1-p)p\frac{c}{3}-p^2c=\frac{cp(1-4p)}{3}>0 .
$$

## Appendix D. Verification map

The labels used above locate the precise formal counterparts below. The table groups deductions under the statements they use. The [companion](../companion/paper.md) gives the calculus and reproduction steps.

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

## Disclosure of AI Assistance

Large language models assisted in the research and manuscript preparation for this project, with distinct roles across stages:

- **Gemini 4 Neon** assisted with initial topic scoping, literature reconnaissance, preliminary modeling and Python prototyping, and workflow coordination.
- **GPT-6.2 Astra** assisted with mathematical exploration, derivation of the divisibility penalty and optimizer rigidity results, end-to-end Lean 4 formalization, the independent operational verification suite, and an independent read-only audit of the formalization and draft manuscripts.
- **GPT-6.2 Sol** assisted with structural manuscript revision, bilingual English/Chinese exposition polishing, LaTeX typesetting, and release-consistency checks.

All formal mathematical claims in the Lean library (22 project files, 180 named theorems and lemmas, and 676 audited exported declarations) are independently machine-checked by the deterministic Lean 4.28.0 kernel with zero `sorry` placeholders and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), supplemented by independent Python operational checks and Lean kernel replay of a concrete 57-line proof certificate. The human author (**Jiao Haonan**) reviewed the work and takes full responsibility for all mathematical claims, framing, and published content.

## References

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
