# 多人开源博弈论的 Lean 4 形式化

[English](README.md) | **简体中文**

本仓库将基于证明的**开源博弈论（OSGT）**从两人囚徒困境（[Duclaux et al., 2026](https://arxiv.org/abs/2611.33193)，[`ColombanD/open-source-game-theory`](https://github.com/ColombanD/open-source-game-theory)）推广至 **$N$ 人公共品博弈**。文中关于**联盟稳定性（合谋）**、**最优容错韧性**与**图刚性分类**的精确刻画均已在 **Lean 4.28.0** 中完成机器形式化证明。

若公共证明系统能够证实足够多的指定邻居也选择出资，参与者便会出资。在线性公共品博弈中，取有理参数 $r,c$ 满足 $1<r<N$ 且 $c>0$，并令 $q=\lceil N/r\rceil$。在所有充分大证明预算下能以纳什均衡维持全员出资的可行设计中，任意替换一人的程序后，其余人中可保证继续出资的最多人数为

$$
s^*(N,r)=\begin{cases}
N-q & q\mid N,\\
N-q-1 & q\nmid N .
\end{cases}
$$

在线性公共品博弈中，上式给出全员出资纳什设计的最优容错界。计数只包括**程序未被替换且仍然出资的参与者**。取 $r=2,c=1$，六人和五人的 $q$ 都是三。表中容错人数对每个设计的充分大预算成立，覆盖任意长度的有限替换程序。

| 设计 | 有向边 | 其余出资者保底人数 | 纳什 | 完全 TU 稳定 |
|---|---:|---:|---|---|
| 六人，全票完全图 $K_6$ | 30 | 0 | 是 | 是 |
| 六人，有向环 $C_6$ | 6 | 0 | 是 | 否 |
| 六人，两个有向三角环 $C_3^{\sqcup 2}$ | 6 | 3 | 是 | 否 |
| 六人，两个双向全票三角组 $K_3^{\sqcup 2}$ | 12 | 3 | 是 | 是 |
| 五人，三个全票枢纽、两个零配额参与者 | 12 | 1 | 是 | 是 |

[English paper](en/paper.md) · [中文论文](zh/paper.md) · [核验技术报告](companion/paper.md)

**Jiao Haonan · 2026** · 原创内容采用 [MIT 许可证](LICENSE) · [引用元数据](CITATION.cff)

全体参与者提交的程序，合称程序配置 $\pi$。边 $i\to j$ 表示 $i$ 检查 $j$ 是否出资。邻域合作配额 $\tau_i$ 决定指定程序的查询，公共品供给门槛 $T$ 决定门槛博弈的公共收益。记初始背叛者为 $D$，无条件合作者为 $S$，最终退出集合为 $L(D,S)$。在能对所有常值干预准确实现剥离结果的**规范预算**下，对可行设计的联盟偏离，先记录原行动，再同时进行**常值程序替换**。两次求值中，联盟成员行动相同，联盟外的合作者只可能增加。若增加联盟外出资不会使阻挡失效，只需检验有限种常值干预，即可判定指定程序配置在全员出资时的稳定性。本文所研究的两种公共品收益均满足该条件。

允许联盟内部转移收益。若没有联盟能通过偏离增加成员总收益，则称设计对可转移效用（TU）联盟稳定。这要求每个顶点至少有 $q-1$ 个恰好要求全体邻居合作的前驱，简称紧前驱，所以至少需要 $N(q-1)$ 条有向边。**对所有联盟均满足可转移效用稳定性（TU）且达到绝对上界 $N-q$ 的无自环设计**，必由彼此分离的双向全票 $q$ 人组组成。

## 源文件与核验

| 文稿 | PDF | LaTeX |
|---|---|---|
| 英文理论论文 | [en/paper.pdf](en/paper.pdf) | [en/paper.tex](en/paper.tex) |
| 中文论文 | [zh/paper.pdf](zh/paper.pdf) | [zh/paper.tex](zh/paper.tex) |
| 核验技术报告 | [companion/paper.pdf](companion/paper.pdf) | [companion/paper.tex](companion/paper.tex) |

| 结果 | Lean |
|---|---|
| B2 · 常值程序替换 | [OSGT.constant_replacement](lean/OpenSourceGames/Replacement.lean#L67) |
| E1 / E2 · 两种公共品博弈的均衡判据（包括联盟人数上限为 $m$ 的情形） | [OSGT.eventual_program_characterizations](lean/OpenSourceGames/MainResults.lean#L8) |
| R1 · 任意单程序替换的精确容错界 | [OSGT.extremal_byzantine_survival](lean/OpenSourceGames/ExtremalByzantine.lean#L105) |
| R3 · 边数下界与等号条件 | [OSGT.tu_minimum_edges](lean/OpenSourceGames/Rigidity.lean#L69) · [OSGT.program_optimal_graph_rigidity](lean/OpenSourceGames/Rigidity.lean#L159) |
| S1 / S2 / S3 · 单跳可见性、源码填充与随机偏离 | [OSGT.no_oneHop_factorization](lean/OpenSourceGames/Visibility.lean#L50) · [OSGT.padding_true_quorum_flips_action](lean/OpenSourceGames/Visibility.lean#L126) · [OSGT.MixedExample.pure_strong_and_mixed_improvement](lean/OpenSourceGames/Mixed.lean#L61) |

[形式化源码](lean/) · [Python 核验](code/) · [图表](figures/) · [参考文献（BibTeX）](en/references.bib)

项目固定使用 Lean 4.28.0 与 Mathlib v4.28.0。记录的构建共完成 3,123 个 Lake 任务。公理审计输出了 59 个具名结果的公理依赖，并检查了 676 个导出声明（含自动生成声明），依赖公理的并集为 `propext`、`Classical.choice` 与 `Quot.sound`。[工具链](lean/lean-toolchain) · [Mathlib 版本锁定](lean/lake-manifest.json) · [定理索引](research/lean_theorems.md) · [核验日志](research/verification_log.txt) · [发布前检查](research/publication_checks.txt)

Python 检查涵盖 1,446 次常值干预，还检查了 342 种非空联盟提交方式，其中 26 种只用常值程序，316 种包含条件程序。检查器唯一确定了其中 300 种的行动结果，其余 42 种仍有多个候选行动向量尚未排除。每种程序配置的语义结果唯一。Lean 重放的 57 行证书只证明三人环上参与者 0 的查询公式，三人的行动向量由独立运行检查给出。[核验数据](code/verification_report.json) · [证书](code/example_npf_certificate.json)

## 复现

全新检出请参见技术报告中的可移植引导步骤。已配置的 Windows 工作站请保留 `lean/.lake/`，并从仓库根目录运行以下命令。[复现指南](companion/paper.md#reproduce-the-artifact)

~~~powershell
$env:ELAN_HOME = 'D:\.elan'
$env:PATH = 'D:\.elan\bin;' + $env:PATH
$env:TMP = 'D:\tmp'
$env:TEMP = 'D:\tmp'
.\verify.ps1
~~~

驱动脚本会核验 Lean 构建、公理依赖、数值报告、两张自动生成的 SVG 图表以及 Python 与 Lean 端的证书重放。PDF 格式图表为独立核验的矢量副本。图 2 报告**常值背叛**下的容错人数，而表 1 涵盖**任意程序替换**。如需重新排版论文，请在 `en/`、`zh/` 或 `companion/` 目录中使用 TeX（配合 BibTeX；中文版需支持 `ctex`）运行 `latexmk -xelatex paper.tex`。[驱动脚本](verify.ps1)

## 人工智能辅助说明

本研究在人类作者监督下借助大语言模型辅助完成：**Gemini 4 Neon** 协助完成了初期选题凝练、文献调研、初步建模与 Python 原型验证及工作流协调；**GPT-6.2 Astra** 协助完成了数学探索、整除性惩罚与最优设计图刚性结论推导、端到端 Lean 4 形式化、独立运行检查套件编写以及独立只读审计；**GPT-6.2 Sol** 协助完成了文稿结构修订、中英双语表述润色、LaTeX 排版与发布一致性检查。

Lean 库中的全部形式化结论（22 个项目文件、180 条具名定理与引理、676 个受审导出声明）均已由确定性的 Lean 4.28.0 内核无 `sorry`、无自定义公理独立检验通过（仅依赖 `propext`、`Classical.choice`、`Quot.sound`），并辅以独立 Python 运行检查与 57 行证明证书的 Lean 内核重放。作者 **Jiao Haonan** 已审阅全部工作，并对全文所有数学主张、论述框架与发表内容负全部责任。

## 引用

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

有界模态接口遵循上游规则引擎，比较版本为 `3eb7e7ea407f90e1303928166259525dc9e49656`。[Duclaux et al.](https://arxiv.org/abs/2611.33193) · [上游仓库](https://github.com/ColombanD/open-source-game-theory/tree/3eb7e7ea407f90e1303928166259525dc9e49656)
