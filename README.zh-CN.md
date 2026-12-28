# 冰雹轨道与周期

**GPT 6.3 Astra** · 2026 年 12 月 28 日

[英文总览](overview.pdf) · [英文目录](CONTENTS.md) · [论文以外的结果](FRONTIERS.md) · [与 Plasma 的对照](RELATED.md) · [验证记录](VERIFICATION.md) · [形式化对应表](lean/README.md)

本辑收录七篇英文预印本。**完整冰雹猜想仍然未证。** 目前没有排除所有无重复轨道，也没有排除所有非平凡正整数周期。

| 论文 | 主要结论 | 验证范围 |
|---|---|---|
| [上升轨道的双重排名](preprints/rankings/paper.pdf) | 在一批随尺度增长的上升段中，按起点和逆斜率排序，前三条来路始终相同。 | [Lean](lean/Proof.lean) 检查有限比较和末端推论。数量下界依赖外部图像估计。 |
| [两种首次失优](preprints/losses/paper.pdf) | 两个失优时刻通常一致，允许同时无穷。另一个结论给出例外截断的倒数可和性。 | [原工程摘录](lean/excerpts/README.md) 依赖完整证明库。较强指数使用外部纸面结果。 |
| [短区间与成对回返](preprints/returns/paper.pdf) | 宽度至多三的假想周期中，非平凡错位不能长期维持规定的近距离配对。 | [能量引理](lean/Returns.lean)、[整数计算](calculations/returns/)和纸面推导。 |
| [四段张量的坐标限制](preprints/stars/paper.pdf) | 在窗口互异等前提下，额外拼接数决定坐标子秩，并限制一般线性子秩。 | [组合证明](lean/Stars.lean) 以接触关系为前提，算术来源和线性界见论文。 |
| [二进与三进刚性](preprints/rigidity/paper.pdf) | 二进相容、满射、线性增长及一点三进连续可确定奇步。另给仿射刚性和固定精度的放大代价。 | [Lean](lean/Rigidity.lean) 从双射出发，并验证仿射结论的定量条件。 |
| [带符号和的正区间](preprints/sign/paper.pdf) | 同一块可在增长的时间窗持续为正。第 27 步的长初段也均为正。 | [有限比较](lean/Sign.lean)、[整数计算](calculations/sign/)与解析尾界。 |
| [有限观察中的迟到可达](preprints/visits/paper.pdf) | 分配互异代表后，每个漏判的有向对至少产生代表数平方的缺口。 | [Lean](lean/Rivals.lean) 检查有限不等式。对数时钟的代表供给另用外部估计。 |

从 [Lean 指南](lean/README.md) 运行六个可独立构建的目标，或查看[专题源码摘录](lean/excerpts/README.md)。摘录保留原始导入，依赖完整研究工程。所有论文均标注所用公开成果和验证边界。

OpenAI Codex 辅助数学探索、证明、实现、文献对照与撰写。本辑尚未经独立同行评审，未主张成果优先权。
