# Coalition Stability and Fault Resilience in Multiplayer Open-Source Game Theory: Verification Companion

Jiao Haonan · Verification companion, 2026

## A three-cycle in 57 proof lines

At proof budget $67{,}108{,}864=2^{26}$, the submitted three-cycle with quota one admits a 57-line certificate. Its last line proves **player 0's guard**, $((\mathrm{plays}(1,C)\land\top)\lor\bot)$, at derivation-tree cost 235,986. The JSON records the submitted programs, query, budget, cost, and derivation. The independent operational check supplies the action vector $(C,C,C)$. [Certificate](../code/example_npf_certificate.json) · [Run data](../code/verification_report.json)

For kernel replay the translator emits a Lean program profile and bounded formula abbreviations. Each referenced line becomes a local proof of its inferred judgment via the corresponding primitive constructor. Repeated references enter the rule's budget expression with multiplicity. Lean checks the numerical side conditions and the source-pattern equalities. The final derivation is widened to the advertised budget. The generated file also checks the queried action at fuel two and equality of the submitted profile with the actual cycle quorum program. The recorded dependency of the generated private witness is `propext` alone. The separate action and profile equalities are checked examples. [Translator](../code/lean_certificate.py) · [Kernel output](../research/verification_log.txt)

The [theory paper](../en/paper.md) derives a graph test for the stability of the designated full-contribution profile. This companion explains what the prover can see, what a proof costs, and what the executable checks establish.

The companion uses the bounded-modal rule interface from the engine of Duclaux et al. [Duclaux et al. (2026)](https://arxiv.org/abs/2611.33193). Their [replication guide](https://github.com/ColombanD/open-source-game-theory/blob/3eb7e7ea407f90e1303928166259525dc9e49656/REPRODUCING.md) distinguishes the rule engine from its arithmetic PA-$S'$ development. The resource-bounded Löb construction follows the budgeted approach of Critch [Critch (2019)](https://doi.org/10.1017/jsl.2017.42). Proof-based institutions motivate the program model [Critch et al. (2022)](https://arxiv.org/abs/2208.07006). A translation to an arithmetic proof predicate with verified size bounds remains open.

## Programs, proof costs and interpretation

The players are $\mathrm{Fin}\,N$ and actions are $C,D$. Formula constructors are play atoms $\mathrm{plays}(j,a)$, $\top,\bot,\land,\lor,\to,\Box_k$, and a primitive diagonal constructor $\delta_g$. Programs have three constructors. A constant returns its action. A search carries a natural budget, a formula and two program branches. A conditional evaluates a test program, compares its output with a literal action, and selects a program branch. Source syntax permits nested searches and conditionals.

Write $\ell(k)=\operatorname{Nat.log2}(k)+1$, so $\ell(0)=1$. Three size functions matter. In raw formula syntax every play atom costs one unit. The size of a search node is $\ell(k)+\mathrm{syntaxSize}(\varphi)+\mathrm{size}(p)+\mathrm{size}(q)+1$. In a transcript, a play atom costs $|\pi(j)|+1$, a binary connective costs one plus the sizes of its children, and a modal or diagonal constructor costs one plus its numeral and child sizes. This charges the referenced program's raw syntax, including dead branches, at every occurrence of an atom. Player identifiers occupy fixed-size slots in this calculus.

Write $\pi\vdash_k\varphi$ for bounded derivability. Each rule pays the size of its conclusion and, if it takes derivations as premises, the budgets it uses for those premises. For example, modus ponens requires $\pi\vdash_a(\psi\to\varphi)$, $\pi\vdash_b\psi$ and $a+b+|\varphi|_\pi\le k$. Budget monotonicity widens a proved bound at a fixed profile. Changing a submitted source can change the availability and the cost of proofs.

The ten propositional constructors implement modus ponens, implication transitivity, the implication $S$ rule, truth introduction, implication to truth, conjunction introduction under a shared antecedent, the two conjunction projections, and the two disjunction injections. The conjunction rule adds both premise budgets even when the antecedent is shared.

The modal constructors implement internalization, bounded distribution, iteration, budget monotonicity inside the modality, and two diagonal directions. Distribution permits $\Box_a(\varphi\to\alpha)\to(\Box_b\varphi\to\Box_c\alpha)$ when $a+b+|\alpha|_\pi\le c$ and the outer transcript covers the conclusion. Both diagonal directions require and charge for an actual derivation of $\Box_f\varphi\to\varphi$. They relate $\delta_g\varphi$ to $\Box_g(\delta_g\varphi)\to\varphi$. This gate is an explicit premise of the derivation tree.

The two source-reading rules inspect syntax at an index in $\pi$. If $\pi(i)$ is a constant $a$, the first rule yields $\psi\to\mathrm{plays}(i,a)$ for any $\psi$. If $\pi(i)$ is a search of $g,\psi$ with literal constant branches $a,b$, the second yields $\Box_g\psi\to\mathrm{plays}(i,a)$. Its conclusion concerns the success branch. The restriction to constant branches applies to this proof rule. The evaluator accepts arbitrary programs in the branches.

Lean defines the Boolean proof oracle by classical decision on $\pi\vdash_k\varphi$. Fuel zero yields no action. A positive-fuel search selects its branch using the oracle, then evaluates that branch with one less fuel. A conditional supplies this same reduced depth to its test and selected branch. Any successful evaluation persists with additional fuel. Every finite program eventually returns an action relative to the oracle, and each profile admits a unique evaluated action vector. In particular, fuel two suffices for a search with literal constant branches.

Truth is defined by recursion on formulas. A play atom is true exactly when the indicated program returns that action at some fuel. A box means bounded derivability at the same profile. The diagonal is interpreted by $[\![\delta_g\varphi]\!]_\pi=(\pi\vdash_g\delta_g\varphi\ \to\ [\![\varphi]\!]_\pi)$. Induction on a derivation proves $\pi\vdash_k\varphi\Rightarrow[\![\varphi]\!]_\pi$. In the source-search case the boxed premise supplies the positive oracle answer. In the two diagonal cases the two sides have the same interpretation by definition. The inductive rules still charge the gated premise.

## From modal cycles to the graph bridge

For each fixed $\pi$, the calculus instantiates the local bounded-modal interface and its propositional extension. The size equations for implication, box and diagonal hold by reduction. To state the abstract cycle theorem, fix a positive length $L$, a bounded-modal structure with these exact size laws, sentences $A_{k,i}$ indexed by $k\in\mathbb N$ and $i\in\mathrm{Fin}\,L$, and natural $C_0,D_0$. For every $k,i$ suppose both the sentence size and a proof of the leg $\Box_k A_{k,(i+1)\bmod L}\to A_{k,i}$ are bounded by $C_0\operatorname{Nat.log2}(k)+D_0$. Then there is $K$ such that for all $k\ge K$ and every $i$ there is $m$ with $2m\le k$ and a proof of $A_{k,i}$ within $m$. Each member receives its own proof bound.

The cost of composition can be read off before taking an asymptotic limit. For $t+1$ consecutive legs at subscript $k$, assume all leg proofs and the sizes of the $t+2$ sentences are bounded by $M$, that $M\ge4$, $\operatorname{Nat.log2}(k)+1\le M$, and $18(t+1)M\le k$. The composed implication has box subscript $k-18tM$ and a proof within $(84t+1)M$. Rotating the chain around a cycle and applying bounded Löb to the resulting self-implication gives the cycle result.

For vertex $i$, the guard enumerates every sublist of exactly $\tau(i)$ distinct out-neighbors, conjoins their cooperation atoms and disjoins the clauses. Its interpretation is precisely that at least $\tau(i)$ out-neighbors cooperate. The quorum program searches that guard and chooses $C$ on success and $D$ on failure. Every index it mentions lies in its out-neighborhood. With degree $d$ and threshold $t\le d$, the syntax contains $\binom{d}{t}$ witness clauses. The large-budget estimates fix the graph and thresholds, so the guard contribution can be large as the graph changes.

Starting with $F$ failed vertices, a collapse round retains earlier failures and adds each nonshielded vertex with fewer than its threshold of remaining out-neighbors. After $N$ iterations the set is fixed. At any budget all members of the collapse fail to cooperate if $F$ fails to cooperate and vertices outside $F\cup S$ submit the quorum program. The proof inducts on rounds and uses soundness for the positive search branch.

For completeness fix $G,\tau$ and write $\beta=\mathrm{graphSyntaxBound}(G,\tau)\ge8$. The bound includes the maximum raw guard length, maximum number of witness sublists, and $2N+8$. Let $z=\lfloor\log_2 k\rfloor$, $M=z+\beta+6$, $f=\lfloor k/2\rfloor$, and $P=128\beta^4$. Consider any candidate supported set $U$ and shield set $S$. Members of $U\cap S$ must submit constant $C$. Every $w\in U\setminus S$ must use the designated program and meet its quota within $U$. Each out-neighbor $j$ of those $w$, including every such $j$ outside $U$, must have source size at most $z+\beta+4$. The completeness cutoff is uniform in $U,S$ and the submitted profile under these hypotheses.

Let $\Phi$ conjoin the cooperation atoms for $U$. Both $\Phi$ and any honest $w$'s guard $G_w$ have profile-sensitive size at most $\beta M$. Select a quota-sized neighbor list from $U$, project its atoms from $\Phi$, form their conjunction, then inject that conjunction into the full guard. The calculus pays for the entire disjunction. This proves $\Phi\to G_w$ with budget $a=32\beta^3M$. It costs at most $64\beta^3M$ to internalize the implication, use bounded distribution to reach $\Box_{a+f+|G_w|_\pi}G_w$, widen to $\Box_kG_w$, and compose with the search-success rule. Constant shields give their cooperation legs directly under the same budget. All legs have antecedent $\Box_f\Phi$. Their conjunction uses at most

$$
P M=128\beta^4(\lfloor\log_2 k\rfloor+\beta+6)
$$

to derive $\Box_f\Phi\to\Phi$. This is a derivation cost. The inner subscript $f$ is charged by its numeral length when writing a formula.

A sufficient headroom condition, used together with $k\ge64$, is

$$
k\ \ge\ (65536P+65536)z+65536P(\beta+8)+262144 .
$$

The right-hand side grows logarithmically at fixed $G,\tau$ and dominates both $2(a+\beta M+16)$ and $16384(PM+\beta M+z+8)$. The first bound gives $a+\beta M+16\le f$, so the widened internal budget is legal. The second gives $8192W\le f$ for $W=PM+|\Phi|_\pi+\lfloor\log_2 f\rfloor+8$. The bounded Löb estimate yields a derivation of $\Phi$ of cost $m$ with $2m\le f$. Modus ponens with $\Phi\to G_w$ costs at most $m+a+\beta M\le k$, so every $w\in U\setminus S$ takes the successful branch. Every shield in $U$ takes its constant branch. All these programs return $C$ at depth two. Canonical constant interventions satisfy the source-size hypothesis and the peeling complement supplies such a $U$.

After an arbitrary coalition deviation, let $D$ be its realized defectors and $S$ its remaining members. The all-budget collapse argument forces the original defect set to contain the canonical collapse seeded by $D$ and shielded by $S$. At any budget satisfying canonical core realization, submitting the corresponding constants realizes exactly that collapse, preserving each cartel member's action. This is the comparison used by the economic reduction. The two profiles enter the argument through separate derivability judgments.

## Source visibility and padding

On the directed three-cycle with threshold one, compare the all-quorum profile with the profile in which player 2 alone submits constant defection. For every sufficiently large common budget, player 0 has identical own source and identical source at its only out-neighbor, player 1. Its depth-two action is $C$ in the first profile and $D$ in the second. Consequently no function on three-player profiles that is invariant on player 0's static one-hop views agrees everywhere with its depth-two action on this cycle. The comparison concerns a reader of source texts. A communication protocol with relayed attestations would require its own observations and semantics.

A flat search with default branch $b$ returns $b$ at depth two whenever $|\varphi|_\pi>k$. In a separate three-player graph, player 0 needs one of players 1 and 2 to cooperate, and player 1 always cooperates. Compare a constant defector at player 2 with a semantically equivalent defector padded by $k$ nested dead branches. For every $k\ge64$ the padded source has size $3k+1$, the neighbors' actions remain $C,D$, and the observer changes from $C$ to $D$. The padding length is chosen for the current budget. The proof uses a guard derivation within 64 in the original profile and the unavoidable conclusion-size cost in the padded profile.

The worst-case resilience theorem still quantifies over unbounded faulty source lengths. A graph has isolated singleton-fault survivors if no vertex in the unshielded core after losing $v$ has $v$ as an out-neighbor. At sufficient budgets this condition and a uniform upper bound $M$ on singleton collapse size guarantee at least $N-M$ honest cooperators after replacing any one program by any DSL term. The measured set erases the faulty vertex even when it returns $C$. Both extremal witnesses satisfy this isolation condition. The divisible construction uses disjoint unanimity cliques. The nondivisible one uses unanimity hubs with threshold-zero peripheral vertices. Thus a potentially oversized faulty source lies outside the guards needed for the survivor proof.

## What the independent evaluator checks

The executable checker stores syntax trees as tagged tuples. Under a fixed profile it infers each certificate line's conclusion and cost from the primitive rule, arguments and earlier lines. References compress the file. If a rule uses a premise twice, both instances contribute to the tree cost. The checker validates the profile indices, existence of earlier premises, source patterns, modal inequalities, final goal and final budget. It exercises eight rejected mutations, including a missing diagonal premise, a changed hidden source and a one-unit budget shortfall for the submitted transcript. [Rule checker and replay](../code/npf_certificates.py) · [Mutation tests](../code/verify_osgt.py) · [Recorded results](../code/verification_report.json)

The exhaustive backward search has an executable cap of 10. Subtract the cost of the conclusion. Each remaining proof premise then has a smaller admissible budget. For a two-premise rule the missing middle formulas occur in paid premises, which bounds their raw enumeration by their profile-sensitive sizes. For a diagonal rule the numeral of the hidden gate subscript occurs in the gate premise and has bounded digit length. The implementation checks affordable budget splits and returns whether some rule succeeds. On budgets 0 through 4 an independent hand-enumerated census is checked for all formulas up to each queried budget on three one-player profiles. The query counts are 94, 94 and 56 respectively for constant $C$, constant $D$ and a budget-2 search of truth. This is executable validation of a second implementation. Its general correctness has no Python-to-Lean refinement theorem in the artifact. [Backward search](../code/bounded_search.py) · [Small census](../code/operational_checks.py) · [primitive_certificates.calculus_exhaustion](../code/verification_report.json)

At larger budgets `Execution` gathers positive evidence by replaying proposed derivations, including joint proofs built by enumerating candidate supports from submitted sources. It considers each candidate joint action mask. A query whose conclusion exceeds its budget must fail. A query whose propositional truth is false in this hypothetical mask must also fail if that mask is the true outcome, by soundness. Unknown modal truth is left undecided. An unresolved query explores both branches. The evaluator retains a mask if every player's predicted action is possible at that program's syntax-tree height. A singleton set of masks determines the joint outcome in this check. Multiple masks record incomplete evidence. This procedure takes programs as inputs. Graph peeling and the union of supported vertex sets are separate comparators in the test harness. [Operational evaluator](../code/operational_checks.py) · [Comparators and tests](../code/verify_osgt.py)

Operational runs cover 1,446 canonical interventions, comprising 15 with one player, 1,296 with two players (both families include loops and thresholds up to out-degree plus one), and 135 interventions on five three-player specifications. Across these interventions the checker caches 160 distinct canonical source profiles. Thirty nested-search/conditional small-budget queries also test evaluation depth. The separate three-player cycle deviation library yields 342 nonempty coalition submissions, of which 26 use constants only and 316 include conditional programs. The checker uniquely determines the action vector in 300 cases. In the other 42 it retains multiple candidates. Every profile has one semantic outcome. The replacement inclusion is checked against every surviving candidate mask, including those in the unresolved cases. [operational.counts and operational.conditional_suite](../code/verification_report.json) · [Enumeration loops](../code/verify_osgt.py)

The graph checks cover 512 viable loop-free graph/threshold configurations on three players and 13,824 disjoint defector/shield assignments. They compare peeling with the union of all supported candidate sets and check rational payoff criteria. Enumeration on four players covers 160,000 viable loop-free graph/threshold configurations. At $q=2$ the TU-stable designs attaining singleton loss two are precisely the three labeled pairings. At $q=3$ no TU-stable design attains loss three. These counts enumerate finite graph problems. They are separate from evaluation of source programs. [small_games and extremal](../code/verification_report.json) · [Graph and payoff tests](../code/verify_osgt.py)

The same suite tests every integer $1\le T<N$ for $2\le N\le7$ on the threshold topology examples, for 36,048 coalition-assignment/threshold cases at $B=3,c=2$. It also exercises the six-player independent-submission lottery with $r=2$, $c=1$ and defection probability $1/8$, obtaining gain $1/48$ for each of the two cartel members. A separate finite padding example at budget 128 changes guard size from 11 to 146 and the outcome from `CCD` to `DCD`. Its dead branch uses a large budget numeral, whereas the quantified Lean witness uses iterated dead branches. [threshold_games, mixed_deviation and operational.padding](../code/verification_report.json) · [Finite tests](../code/verify_osgt.py)

The topology comparison reports the minimum survivor count after constant defection and checks Nash independently at every vertex. The two quantifiers matter if singleton losses differ. On a unanimity clique of size eleven plus an isolated zero-quota player at $N=12,r=3$, the worst fault leaves only one survivor, yet defection at the isolated vertex is profitable. The checker exercises this uneven-loss case. [Topology checks](../code/verify_osgt.py) · [Data and regenerated figures](../code/verification_report.json)

## Reproduce the artifact

Use Git, Elan, and Python 3.12. From a fresh checkout on a system with Elan and Python on the path, install the pinned toolchain and fetch the Mathlib cache once. The following shell commands stop on an unsuccessful step. Run them from the repository root.

~~~sh
set -e
elan toolchain install leanprover/lean4:v4.28.0
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
python3 -B code/verify_osgt.py
python3 -B code/verify_osgt.py --replay code/example_npf_certificate.json
python3 -B code/lean_certificate.py \
    code/example_npf_certificate.json --check-lean
~~~

In the supplied Windows setup, use the pinned D: locations. The driver checks the cached Mathlib git revision before it builds. On a fresh Windows setup, install the toolchain and run `lake exe cache get` from `lean/` after setting these variables and before invoking the driver. Preserve an existing `lean/.lake/` cache. The workstation's Python interpreter is at `D:/.conda/envs/pytorch/python.exe`.

~~~powershell
$env:ELAN_HOME = 'D:\.elan'
$env:PATH = 'D:\.elan\bin;' + $env:PATH
$env:TMP = 'D:\tmp'
$env:TEMP = 'D:\tmp'
$env:MATHLIB_CACHE_DIR = 'D:\tmp\mathlib-cache'
.\verify.ps1
~~~

The recorded run used Lean 4.28.0 (`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`), Mathlib v4.28.0 (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`), and Python 3.12.3. `--write` refreshes the JSON report, the certificate JSON and the two SVG figures. Routine verification reconstructs and compares those four files in memory. The figure PDFs are vector copies checked separately against the SVGs. [Driver](../verify.ps1) · [Build and certificate log](../research/verification_log.txt) · [Generated data](../code/verification_report.json)

## Module and dependency census

The library comprises 20 source modules. The table gives each module's responsibility and one declaration defined in that file. The [public entry point](../lean/OpenSourceGames.lean) imports eight terminal modules. Their transitive closure reaches all 20. The separate [axiom audit](../lean/Audit.lean) imports the public entry point. These two files bring the source scan to 22. The [source index](../research/lean_theorems.md) enumerates 180 explicitly named public theorems and lemmas, using the spelling at each declaration site.

| Project module | Responsibility and traced declaration |
|---|---|
| [lean/OpenSourceGames/Asymptotics.lean](../lean/OpenSourceGames/Asymptotics.lean) | Numeral costs and eventual logarithmic headroom. [`OSGT.linear_log2_add_le`](../lean/OpenSourceGames/Asymptotics.lean#L47) |
| [lean/OpenSourceGames/BoundedGL.lean](../lean/OpenSourceGames/BoundedGL.lean) | Modal rules, chain composition and cycle proof. [`OSGT.BoundedGL.cycle_pblt`](../lean/OpenSourceGames/BoundedGL.lean#L279) |
| [lean/OpenSourceGames/Payoffs.lean](../lean/OpenSourceGames/Payoffs.lean) | Binary actions and rational public-goods payoffs. [`OSGT.linearPGG`](../lean/OpenSourceGames/Payoffs.lean#L27) |
| [lean/OpenSourceGames/TransparencyGraph.lean](../lean/OpenSourceGames/TransparencyGraph.lean) | Finite graph pruning and example topologies. [`OSGT.shieldCollapse_fixed`](../lean/OpenSourceGames/TransparencyGraph.lean#L168) |
| [lean/OpenSourceGames/NPlayerEngine.lean](../lean/OpenSourceGames/NPlayerEngine.lean) | Source language, evaluator and proof semantics. [`OSGT.NPf_sound`](../lean/OpenSourceGames/NPlayerEngine.lean#L315) |
| [lean/OpenSourceGames/PayoffAlgebra.lean](../lean/OpenSourceGames/PayoffAlgebra.lean) | Changes in payoff under lost cooperation. [`OSGT.linear_payoffChange`](../lean/OpenSourceGames/PayoffAlgebra.lean#L40) |
| [lean/OpenSourceGames/PublicGoods.lean](../lean/OpenSourceGames/PublicGoods.lean) | Program updates and coalition equilibrium predicates. [`OSGT.IsProgramNash`](../lean/OpenSourceGames/PublicGoods.lean#L22) |
| [lean/OpenSourceGames/CoreEquivalence.lean](../lean/OpenSourceGames/CoreEquivalence.lean) | Derivation of canonical graph outcomes. [`OSGT.theorem1_exact_core_equivalence`](../lean/OpenSourceGames/CoreEquivalence.lean#L565) |
| [lean/OpenSourceGames/Replacement.lean](../lean/OpenSourceGames/Replacement.lean) | Domination by constant submissions for a realized cartel. [`OSGT.constant_replacement`](../lean/OpenSourceGames/Replacement.lean#L67) |
| [lean/OpenSourceGames/Equilibria.lean](../lean/OpenSourceGames/Equilibria.lean) | Payoff-specific finite cartel tests. [`OSGT.threshold_coalitions_iff`](../lean/OpenSourceGames/Equilibria.lean#L177) |
| [lean/OpenSourceGames/MainResults.lean](../lean/OpenSourceGames/MainResults.lean) | Joint budget and parameter quantifiers. [`OSGT.eventual_program_characterizations`](../lean/OpenSourceGames/MainResults.lean#L8) |
| [lean/OpenSourceGames/Extremal.lean](../lean/OpenSourceGames/Extremal.lean) | Sharp graph loss bound and attaining designs. [`OSGT.extremal_singleton_loss`](../lean/OpenSourceGames/Extremal.lean#L214) |
| [lean/OpenSourceGames/ExtremalEquilibria.lean](../lean/OpenSourceGames/ExtremalEquilibria.lean) | Program equilibrium and constant-defector losses. [`OSGT.extremal_program_singleton_loss`](../lean/OpenSourceGames/ExtremalEquilibria.lean#L52) |
| [lean/OpenSourceGames/ExtremalByzantine.lean](../lean/OpenSourceGames/ExtremalByzantine.lean) | Honest survivors under arbitrary single replacements. [`OSGT.extremal_byzantine_survival`](../lean/OpenSourceGames/ExtremalByzantine.lean#L105) |
| [lean/OpenSourceGames/Rigidity.lean](../lean/OpenSourceGames/Rigidity.lean) | Tight predecessors and equality-case classification. [`OSGT.program_optimal_graph_rigidity`](../lean/OpenSourceGames/Rigidity.lean#L159) |
| [lean/OpenSourceGames/TopologicalEquilibria.lean](../lean/OpenSourceGames/TopologicalEquilibria.lean) | Clique and cycle blocking thresholds. [`OSGT.threshold_complete_separation`](../lean/OpenSourceGames/TopologicalEquilibria.lean#L64) |
| [lean/OpenSourceGames/ModularTopology.lean](../lean/OpenSourceGames/ModularTopology.lean) | Blockwise directed cycles and shielding. [`OSGT.modularCycle_program_equilibria`](../lean/OpenSourceGames/ModularTopology.lean#L160) |
| [lean/OpenSourceGames/Hybrid.lean](../lean/OpenSourceGames/Hybrid.lean) | Maximum participation with designated outsiders submitting constant D. [`OSGT.max_equilibrium_participation`](../lean/OpenSourceGames/Hybrid.lean#L221) |
| [lean/OpenSourceGames/Visibility.lean](../lean/OpenSourceGames/Visibility.lean) | Equal private views and source-padding witnesses. [`OSGT.no_oneHop_factorization`](../lean/OpenSourceGames/Visibility.lean#L50) |
| [lean/OpenSourceGames/Mixed.lean](../lean/OpenSourceGames/Mixed.lean) | Independent lottery over submitted constants. [`OSGT.MixedExample.pure_strong_and_mixed_improvement`](../lean/OpenSourceGames/Mixed.lean#L61) |

The reproduction driver scans locally owned sources for proof placeholders and explicit custom axiom declarations. The saved run reports 3,123 Lake jobs including dependencies. The audit executes 59 individual `#print axioms` commands, then collects transitive axiom dependencies for every environment entry under the `OSGT` prefix classified by Lean as a theorem or axiom. This includes generated declarations. The combined count is 676, and their union of dependencies is `propext`, `Classical.choice` and `Quot.sound`. Individual results can use a smaller subset. The conclusion-size theorem uses `propext` and `Quot.sound`. The driver and inventory measure different objects. [Audit code](../lean/Audit.lean) · [Driver](../verify.ps1) · [Recorded output](../research/verification_log.txt)

## Formal verification map

| Topic | Lean declarations |
|---|---|
| Source language and interpreter | [`OSGT.NProg`](../lean/OpenSourceGames/NPlayerEngine.lean#L41), [`OSGT.NFormula`](../lean/OpenSourceGames/NPlayerEngine.lean#L30), [`OSGT.Profile`](../lean/OpenSourceGames/NPlayerEngine.lean#L47), [`OSGT.proofSearch`](../lean/OpenSourceGames/NPlayerEngine.lean#L191), [`OSGT.neval`](../lean/OpenSourceGames/NPlayerEngine.lean#L201), [`OSGT.evaluatesTo_exists`](../lean/OpenSourceGames/NPlayerEngine.lean#L291), [`OSGT.evaluatesTo_unique`](../lean/OpenSourceGames/NPlayerEngine.lean#L295) |
| Semantics and bounded transcript | [`OSGT.NPf`](../lean/OpenSourceGames/NPlayerEngine.lean#L103), [`OSGT.NFormula.interp`](../lean/OpenSourceGames/NPlayerEngine.lean#L303), [`OSGT.NPf_sound`](../lean/OpenSourceGames/NPlayerEngine.lean#L315), [`OSGT.NPf_size_le`](../lean/OpenSourceGames/NPlayerEngine.lean#L162) |
| Shared and exact modal interface | [`OSGT.BoundedGL`](../lean/OpenSourceGames/BoundedGL.lean#L23), [`OSGT.BoundedGL.SizeExact`](../lean/OpenSourceGames/BoundedGL.lean#L60), [`OSGT.BoundedGL.chain_compose`](../lean/OpenSourceGames/BoundedGL.lean#L246), [`OSGT.BoundedGL.cycle_pblt`](../lean/OpenSourceGames/BoundedGL.lean#L279), [`OSGT.BoundedGL.pblt_bounded`](../lean/OpenSourceGames/BoundedGL.lean#L183) |
| Instantiation and local guards | [`OSGT.npfBoundedGL`](../lean/OpenSourceGames/NPlayerEngine.lean#L353), [`OSGT.npfBoundedGL_sizeExact`](../lean/OpenSourceGames/NPlayerEngine.lean#L370), [`OSGT.quorumGuard`](../lean/OpenSourceGames/NPlayerEngine.lean#L440), [`OSGT.quorumBot_isGraphLocal`](../lean/OpenSourceGames/NPlayerEngine.lean#L454) |
| Collapse, cost and realization | [`OSGT.shieldCascade_no_playC`](../lean/OpenSourceGames/CoreEquivalence.lean#L36), [`OSGT.graphSyntaxBound`](../lean/OpenSourceGames/CoreEquivalence.lean#L231), [`OSGT.standard_bot_size_le`](../lean/OpenSourceGames/CoreEquivalence.lean#L262), [`OSGT.shieldCore_completeness`](../lean/OpenSourceGames/CoreEquivalence.lean#L315), [`OSGT.theorem1_exact_core_equivalence`](../lean/OpenSourceGames/CoreEquivalence.lean#L565) |
| Canonical replacement | [`OSGT.CanonicalAt`](../lean/OpenSourceGames/Replacement.lean#L22), [`OSGT.eventually_canonical`](../lean/OpenSourceGames/Replacement.lean#L26), [`OSGT.constant_replacement`](../lean/OpenSourceGames/Replacement.lean#L67), [`OSGT.stable_iff_canonical`](../lean/OpenSourceGames/Replacement.lean#L124) |
| Source access and the padding witness | [`OSGT.threeCycle_same_view_opposite_actions`](../lean/OpenSourceGames/Visibility.lean#L18), [`OSGT.no_oneHop_factorization`](../lean/OpenSourceGames/Visibility.lean#L50), [`OSGT.overbudget_search_defaults`](../lean/OpenSourceGames/Visibility.lean#L63), [`OSGT.padding_true_quorum_flips_action`](../lean/OpenSourceGames/Visibility.lean#L126) |
| Worst-case guarantee | [`OSGT.isolated_survives_arbitrary_code`](../lean/OpenSourceGames/ExtremalByzantine.lean#L63), [`OSGT.extremal_byzantine_survival`](../lean/OpenSourceGames/ExtremalByzantine.lean#L105) |

## Disclosure of AI Assistance

Large language models assisted in the research and manuscript preparation for this project, with distinct roles across stages:

- **Gemini 4 Neon** assisted with initial topic scoping, literature reconnaissance, preliminary modeling and Python prototyping, and workflow coordination.
- **GPT-6.2 Astra** assisted with mathematical exploration, derivation of the divisibility penalty and optimizer rigidity results, end-to-end Lean 4 formalization, the independent operational verification suite, and an independent read-only audit of the formalization and draft manuscripts.
- **GPT-6.2 Sol** assisted with structural manuscript revision, bilingual English/Chinese exposition polishing, LaTeX typesetting, and release-consistency checks.

All formal mathematical claims in the Lean library (22 project files, 180 named theorems and lemmas, and 676 audited exported declarations) are independently machine-checked by the deterministic Lean 4.28.0 kernel with zero `sorry` placeholders and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), supplemented by independent Python operational checks and Lean kernel replay of a concrete 57-line proof certificate. The human author (**Jiao Haonan**) reviewed the work and takes full responsibility for all mathematical claims, framing, and published content.

## References

Andrew Critch (2019). [A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust Cooperation Criterion for Open-Source Game Theory](https://doi.org/10.1017/jsl.2017.42). The Journal of Symbolic Logic 84(4), 1368–1381.

Andrew Critch, Michael Dennis, and Stuart Russell (2022). [Cooperative and Uncooperative Institution Designs: Surprises and Problems in Open-Source Game Theory](https://arxiv.org/abs/2208.07006). arXiv:2208.07006.

Colomban Duclaux, Riccardo Formenti, Pepijn Cobben, Terry Jingchen Zhang, Bernhard Schölkopf, and Zhijing Jin (2026). [Formalization, Transparency, and Collusion in Open-Source Game Theory](https://arxiv.org/abs/2611.33193). arXiv:2611.33193. [Upstream repository](https://github.com/ColombanD/open-source-game-theory).
