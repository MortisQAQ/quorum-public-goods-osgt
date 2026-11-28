# Multiplayer Open-Source Game Theory, Mechanized

**English** | [简体中文](README_zh.md)

This repository extends proof-based **Open-Source Game Theory (OSGT)** from the two-player Prisoner's Dilemma ([Duclaux et al., 2026](https://arxiv.org/abs/2611.33193), [`ColombanD/open-source-game-theory`](https://github.com/ColombanD/open-source-game-theory)) to **$N$-player public-goods games**. Its theorems on **coalition stability (collusion)**, **optimal fault resilience**, and **graph rigidity** are fully mechanized in **Lean 4.28.0**.

Players contribute if a public prover can establish that enough designated neighbors also contribute. In the linear public-goods game, take rational parameters $r,c$ with $1<r<N$ and $c>0$, and set $q=\lceil N/r\rceil$. Among viable designs sustaining full contribution in Nash equilibrium at all sufficiently large proof budgets, the largest guarantee after one arbitrary program replacement is

$$
s^*(N,r)=\begin{cases}
N-q & q\mid N,\\
N-q-1 & q\nmid N .
\end{cases}
$$

This gives the optimal resilience bound for full-contribution Nash designs in the linear public-goods game. The count includes only **players whose programs were not replaced and who still contribute**. Taking $r=2,c=1$ gives $q=3$ for both six and five players. The survival counts in the table hold for sufficiently large budgets per design and cover arbitrary finite replacement programs.

| Design | Directed edges | Other contributors guaranteed | Nash | Full TU |
|---|---:|---:|---|---|
| Six, unanimity clique $K_6$ | 30 | 0 | Yes | Yes |
| Six, directed cycle $C_6$ | 6 | 0 | Yes | No |
| Six, two directed triangles $C_3^{\sqcup 2}$ | 6 | 3 | Yes | No |
| Six, two bidirected unanimity triangles $K_3^{\sqcup 2}$ | 12 | 3 | Yes | Yes |
| Five, three unanimity hubs and two zero-quota players | 12 | 1 | Yes | Yes |

[English paper](en/paper.md) · [中文论文](zh/paper.md) · [Verification companion](companion/paper.md)

**Jiao Haonan · 2026** · Original contributions under the [MIT License](LICENSE) · [Citation metadata](CITATION.cff)

The programs submitted by all players form a program profile $\pi$. An edge $i\to j$ means that $i$ checks whether $j$ contributes. Each player's neighborhood cooperation quota $\tau_i$ determines the query of its designated program, while the public-good provision threshold $T$ governs the payoff in the threshold game. Write $D$ for the initial defectors, $S$ for the unconditional cooperators, and $L(D,S)$ for the final loss set. For a viable design at a **canonical budget** (which realizes the peeling outcome for every constant intervention), record the coalition's realized actions after a deviation and replace all its programs simultaneously by the matching constants. Its members keep their actions, and its outsiders can only cooperate more. If that increase in outside cooperation preserves blocking, only finitely many constant interventions need to be tested for stability of the **designated full-contribution profile**. Both public-goods payoffs satisfy this condition.

Suppose transfers within a coalition are allowed. A design is transferable-utility (TU) coalition-stable if no coalition can increase its members' total payoff by deviating. This requires every vertex to have at least $q-1$ tight predecessors (predecessors whose quota requires every declared out-neighbor to contribute), and therefore at least $N(q-1)$ directed edges. **Any loopless design that satisfies full TU stability across all coalitions and attains the absolute upper bound $N-q$** must partition the players into disjoint bidirected unanimity $q$-cliques.

## Sources and checks

| Edition | PDF | LaTeX |
|---|---|---|
| English theory paper | [en/paper.pdf](en/paper.pdf) | [en/paper.tex](en/paper.tex) |
| Chinese theory paper | [zh/paper.pdf](zh/paper.pdf) | [zh/paper.tex](zh/paper.tex) |
| Verification companion | [companion/paper.pdf](companion/paper.pdf) | [companion/paper.tex](companion/paper.tex) |

| Result | Lean |
|---|---|
| B2 · Constant replacement | [OSGT.constant_replacement](lean/OpenSourceGames/Replacement.lean#L67) |
| E1 / E2 · Public-goods equilibrium tests (including coalitions capped at size $m$) | [OSGT.eventual_program_characterizations](lean/OpenSourceGames/MainResults.lean#L8) |
| R1 · Arbitrary single-program replacement | [OSGT.extremal_byzantine_survival](lean/OpenSourceGames/ExtremalByzantine.lean#L105) |
| R3 · Edge bound and rigidity | [OSGT.tu_minimum_edges](lean/OpenSourceGames/Rigidity.lean#L69) · [OSGT.program_optimal_graph_rigidity](lean/OpenSourceGames/Rigidity.lean#L159) |
| S1 / S2 / S3 · One-hop access, padding, and lotteries | [OSGT.no_oneHop_factorization](lean/OpenSourceGames/Visibility.lean#L50) · [OSGT.padding_true_quorum_flips_action](lean/OpenSourceGames/Visibility.lean#L126) · [OSGT.MixedExample.pure_strong_and_mixed_improvement](lean/OpenSourceGames/Mixed.lean#L61) |

[Lean sources](lean/) · [Python checks](code/) · [Figures](figures/) · [BibTeX](en/references.bib)

Lean 4.28.0 and Mathlib v4.28.0 are pinned. The recorded build completed 3,123 Lake jobs. The audit prints axiom dependencies for 59 named results and checks 676 exported declarations, including generated ones. The dependency union consists of `propext`, `Classical.choice` and `Quot.sound`. [Toolchain](lean/lean-toolchain) · [Mathlib pin](lean/lake-manifest.json) · [Theorem index](research/lean_theorems.md) · [Verification log](research/verification_log.txt) · [Publication checks](research/publication_checks.txt)

The Python checks cover 1,446 constant interventions and 342 nonempty coalition submissions, of which 26 use constants only and 316 include conditional programs. The operational checker uniquely determines the action vector in 300 cases, while 42 retain multiple unexcluded candidate vectors. Each profile has a unique semantic outcome. The 57-line certificate replayed in Lean certifies only player 0's guard on the three-cycle; the three-player action vector is verified by the separate operational check. [Verification data](code/verification_report.json) · [Certificate](code/example_npf_certificate.json)

## Reproduction

On a fresh checkout, see the portable bootstrap in the companion. On the configured Windows workstation, preserve `lean/.lake/` and run the driver from the repository root. [Reproduction guide](companion/paper.md#reproduce-the-artifact)

~~~powershell
$env:ELAN_HOME = 'D:\.elan'
$env:PATH = 'D:\.elan\bin;' + $env:PATH
$env:TMP = 'D:\tmp'
$env:TEMP = 'D:\tmp'
.\verify.ps1
~~~

The driver checks the build, axioms, numerical report, two generated SVGs, and certificate replay in Python and Lean. The figure PDFs are separately checked vector reproductions. Figure 2 reports survival under **constant defection**, while Table 1 covers **arbitrary program replacement**. To typeset, run `latexmk -xelatex paper.tex` from `en/`, `zh/` or `companion/` using TeX with BibTeX and `ctex` for Chinese. [Driver](verify.ps1)

## AI Assistance

Large language models assisted in this research under human supervision: **Gemini 4 Neon** assisted with initial topic scoping, literature reconnaissance, preliminary modeling and Python prototyping, and workflow coordination; **GPT-6.2 Astra** assisted with mathematical exploration, derivation of the divisibility penalty and optimizer rigidity results, end-to-end Lean 4 formalization, the independent operational verification suite, and an independent read-only audit; and **GPT-6.2 Sol** assisted with structural manuscript revision, bilingual exposition polishing, LaTeX typesetting, and release-consistency checks.

All formal claims in the Lean library (22 project files, 180 named theorems and lemmas, 676 audited exported declarations) are machine-checked by the deterministic Lean 4.28.0 kernel with zero `sorry` placeholders and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), supplemented by independent Python operational checks and Lean kernel replay of the 57-line proof certificate. The author (**Jiao Haonan**) reviewed the work and takes full responsibility for all mathematical claims, framing, and published content.

## Citation

~~~bibtex
@misc{quorum_public_goods_2026,
  author = {Jiao, Haonan},
  title = {Coalition Stability and Fault Resilience in Multiplayer Open-Source Game Theory:
           Exact Bounds, Rigidity, and Lean 4 Formalization},
  year = {2026},
  howpublished = {Research manuscript with a Lean 4 formalization},
  url = {https://github.com/MortisQAQ/quorum-public-goods-osgt}
}

@misc{duclaux2026,
  author = {Colomban Duclaux and Riccardo Formenti and Pepijn Cobben and
            Terry Jingchen Zhang and Bernhard Sch{\"o}lkopf and Zhijing Jin},
  title = {Formalization, Transparency, and Collusion in Open-Source Game Theory},
  year = {2026},
  eprint = {2611.33193},
  archivePrefix = {arXiv},
  url = {https://arxiv.org/abs/2611.33193}
}
~~~

The bounded-modal interface follows the upstream rule engine at commit `3eb7e7ea407f90e1303928166259525dc9e49656`. [Duclaux et al.](https://arxiv.org/abs/2611.33193) · [Upstream repository](https://github.com/ColombanD/open-source-game-theory/tree/3eb7e7ea407f90e1303928166259525dc9e49656)
