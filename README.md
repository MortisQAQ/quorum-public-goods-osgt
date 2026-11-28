# How much cooperation survives one fault?

**一次程序故障后，还有多少人继续出资？**

Players contribute if a public prover can establish that enough designated neighbors also contribute. In the linear public-goods game, take rational parameters $r,c$ with $1<r<N$ and $c>0$, and set $q=\lceil N/r\rceil$. Among viable designs sustaining full contribution in Nash equilibrium at all sufficiently large proof budgets, the largest guarantee after one arbitrary program replacement is

$$
s^*(N,r)=\begin{cases}
N-q & q\mid N,\\
N-q-1 & q\nmid N .
\end{cases}
$$

在线性公共品博弈中，上式给出全员出资纳什设计的最优容错界。计数只包括**程序未被替换且仍然出资的参与者**。取 $r=2,c=1$，六人和五人的 $q$ 都是三。表中容错人数对每个设计的充分大预算成立，覆盖任意长度的有限替换程序。

| Design / 设计 | Edges / 有向边 | Other contributors guaranteed / 其余出资者保底人数 | Nash / 纳什 | Full TU / 完全 TU 稳定 |
|---|---:|---:|---|---|
| Six / 六人，全票完全图 $K_6$ | 30 | 0 | Yes / 是 | Yes / 是 |
| Six / 六人，有向环 $C_6$ | 6 | 0 | Yes / 是 | No / 否 |
| Six / 六人，两个有向三角环 $C_3^{\sqcup 2}$ | 6 | 3 | Yes / 是 | No / 否 |
| Six / 六人，两个双向全票三角组 $K_3^{\sqcup 2}$ | 12 | 3 | Yes / 是 | Yes / 是 |
| Five / 五人，三个全票枢纽、两个零配额参与者 | 12 | 1 | Yes / 是 | Yes / 是 |

[English paper](en/paper.md) · [中文论文](zh/paper.md) · [Verification companion](companion/paper.md)

**Jiao Haonan · 2026** · Original contributions under the [MIT License](LICENSE) · [Citation metadata](CITATION.cff)

For a viable design at a canonical budget, record the cartel's actions after a deviation and replace all its programs simultaneously by the matching constants. Its members keep their actions, and its outsiders can only cooperate more. If that change preserves blocking, only finitely many constant interventions need to be tested for stability of the **designated full-contribution profile**. Both public-goods payoffs satisfy this condition.

全体参与者提交的程序，合称程序配置 $\pi$。边 $i\to j$ 表示 $i$ 检查 $j$ 是否出资。邻域合作配额 $\tau_i$ 决定指定程序的查询，公共品供给门槛 $T$ 决定门槛博弈的公共收益。记初始背叛者为 $D$，无条件合作者为 $S$，最终退出集合为 $L(D,S)$。在能对所有常值干预准确实现剥离结果的**规范预算**下，先记录联盟偏离后产生的全部行动，再同时进行**常值程序替换**。两次求值中，联盟成员行动相同，联盟外的合作者只可能增加。若增加联盟外出资不会使阻挡失效，只需检验有限种常值干预，即可判定指定程序配置在全员出资时的稳定性。

允许联盟内部转移收益。若没有联盟能通过偏离增加成员总收益，则称设计对可转移效用（TU）联盟稳定。这要求每个顶点至少有 $q-1$ 个恰好要求全体邻居合作的前驱，简称紧前驱，所以至少需要 $N(q-1)$ 条有向边。**若无自环设计对所有联盟均满足可转移效用稳定性，且达到绝对上界 $N-q$，**它必由彼此分离的双向全票 $q$ 人组组成。

## Sources and checks / 源文件与核验

| Edition / 文稿 | PDF | LaTeX |
|---|---|---|
| English theory paper | [en/paper.pdf](en/paper.pdf) | [en/paper.tex](en/paper.tex) |
| 中文论文 | [zh/paper.pdf](zh/paper.pdf) | [zh/paper.tex](zh/paper.tex) |
| Verification companion | [companion/paper.pdf](companion/paper.pdf) | [companion/paper.tex](companion/paper.tex) |

| Result / 结果 | Lean |
|---|---|
| B2 · Constant replacement / 常值程序替换 | [OSGT.constant_replacement](lean/OpenSourceGames/Replacement.lean#L67) |
| E1 / E2 · Public-goods equilibrium tests / 两种公共品博弈的均衡判据（包括联盟人数上限为 $m$ 的情形） | [OSGT.eventual_program_characterizations](lean/OpenSourceGames/MainResults.lean#L8) |
| R1 · Arbitrary single-program replacement / 任意单程序替换的精确容错界 | [OSGT.extremal_byzantine_survival](lean/OpenSourceGames/ExtremalByzantine.lean#L105) |
| R3 · Edge bound and rigidity / 边数下界与等号条件 | [OSGT.tu_minimum_edges](lean/OpenSourceGames/Rigidity.lean#L69) · [OSGT.program_optimal_graph_rigidity](lean/OpenSourceGames/Rigidity.lean#L159) |
| S1 / S2 / S3 · One-hop access, padding, and lotteries / 单跳可见性、源码填充与随机偏离 | [OSGT.no_oneHop_factorization](lean/OpenSourceGames/Visibility.lean#L50) · [OSGT.padding_true_quorum_flips_action](lean/OpenSourceGames/Visibility.lean#L126) · [OSGT.MixedExample.pure_strong_and_mixed_improvement](lean/OpenSourceGames/Mixed.lean#L61) |

[Lean sources / 形式化源码](lean/) · [Python checks / Python 核验](code/) · [Figures / 图表](figures/) · [BibTeX / 文献](en/references.bib)

Lean 4.28.0 and Mathlib v4.28.0 are pinned. The recorded build completed 3,123 Lake jobs. The audit prints axiom dependencies for 59 named results and checks 676 exported declarations, including generated ones. The dependency union consists of `propext`, `Classical.choice` and `Quot.sound`. [Toolchain](lean/lean-toolchain) · [Mathlib pin](lean/lake-manifest.json) · [Theorem index](research/lean_theorems.md) · [Verification log](research/verification_log.txt) · [Publication checks](research/publication_checks.txt)

Python 检查涵盖 1,446 次常值干预，还检查了 342 种非空联盟提交方式。其中 26 种只用常值程序，316 种包含条件程序。检查器唯一确定了其中 300 种的行动结果，其余 42 种仍有多个候选行动向量尚未排除。每种程序配置的语义结果唯一。Lean 重放的 57 行证书只证明三人环上参与者 0 的查询公式，三人的行动向量由独立运行检查给出。[核验数据](code/verification_report.json) · [证书](code/example_npf_certificate.json)

## Reproduction / 复现

On a fresh checkout, see the portable bootstrap in the companion. On the configured Windows workstation, preserve the Lean cache and run the driver from the repository root. 全新检出请参见技术报告。已配置的 Windows 工作站请保留 `lean/.lake/`，并从仓库根目录运行以下命令。[Reproduction guide / 复现指南](companion/paper.md#reproduce-the-artifact)

~~~powershell
$env:ELAN_HOME = 'D:\.elan'
$env:PATH = 'D:\.elan\bin;' + $env:PATH
$env:TMP = 'D:\tmp'
$env:TEMP = 'D:\tmp'
.\verify.ps1
~~~

The driver checks the build, axioms, numerical report, two generated SVGs, and certificate replay in Python and Lean. The figure PDFs are separately checked vector reproductions. Figure 2 reports survival under **constant defection**, while Table 1 covers **arbitrary program replacement**. To typeset, run `latexmk -xelatex paper.tex` from `en/`, `zh/` or `companion/` using TeX with BibTeX and `ctex` for Chinese. [Driver](verify.ps1)

## Citation / 引用

~~~bibtex
@misc{quorum_public_goods_2026,
  author = {Jiao, Haonan},
  title = {How Much Cooperation Survives One Fault?
           Program Equilibrium in Quorum Public-Goods Games},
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

The bounded-modal interface follows the upstream rule engine. 比较版本为 `3eb7e7ea407f90e1303928166259525dc9e49656`。[Duclaux et al.](https://arxiv.org/abs/2611.33193) · [Upstream repository](https://github.com/ColombanD/open-source-game-theory/tree/3eb7e7ea407f90e1303928166259525dc9e49656)
