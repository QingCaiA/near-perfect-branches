# 查新报告与贡献边界

检索日期为 2026 年 12 月 12–13 日，最终比较依据为[已编译的 Lean 声明](verification/statements.txt)。问题的公开时间、构造的归属、必要性证明以及形式化记录分开评价。

## 原问题和最接近的先例

1. [Shevelev 的预印本](https://arxiv.org/abs/1011.6160) 可追溯到 2010 年 11 月 29 日。[Pollack 与 Shevelev，2012](https://pollack.uga.edu/pnp-4.pdf) 给出三个构造族，包括由梅森素数产生的例子。族的参数可以写成无界的整数变量，但其素性条件有多少解是另一个问题。
2. [Ren 与 Chen 原文，页 520–521](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/07195AD6B597AFD416F0AE1935286E3F/S0004972713000178a.pdf/on_nearperfect_numbers_with_two_distinct_prime_factors.pdf#page=2) 的首页列明收稿于 2012 年 12 月 29 日，接受于 2013 年 1 月 12 日，在线首发于 **2013 年 3 月 11 日**。这是本次能核实的猜想 1.3 最早公开日期。定理 1.2 在恰有两个不同素因子时列出三族和 40。三族的形式分别为 $2^{t-1}(2^t-2^j-1)$、$2^{2p-1}(2^p-1)$ 和 $2^{p-1}(2^p-1)^2$，须保留原文素性及参数条件。猜想 1.3 对每个固定的 $k\ge3$ 分别断言有限性，未要求统一约束全部 $k$。
3. [Tang、Ren 与 Li，2013](https://www.impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/133/2/87083/on-near-perfect-and-deficient-perfect-numbers) 排除三个不同素因子的奇近完全数。[Tang、Ma 与 Feng，2016 年 3 月 3 日](https://www.impan.pl/shop/publication/transaction/download/product/91454) 研究四个不同素因子的奇数。两者均未覆盖本项目主分类的偶数范围。
4. [Yanbin Li 与 Qunying Liao，2015 年，JKMS 52(4)，751–763](https://doi.org/10.4134/JKMS.2015.52.4.751) 是最直接先例。[定理 2.1](https://koreascience.or.kr/article/JAKO201520448049067.pdf#page=4) 在奇部为 $p_1p_2$ 的假设下给出三个参数判据，第 (1) 项对应冗余因子包含整个奇部。定理 3.1 另处理 $p_1^2p_2$，两处均按 $p_1<p_2$ 排序。引理 1.8 已讨论冗余因子与奇部指数的奇偶性。
5. 该文[第 757–758 页](https://koreascience.or.kr/article/JAKO201520448049067.pdf#page=7)在定理 2.1 后选取参数，引用新梅森猜想，并列出八个三素因子例子。可检索的文本层对较小素数的指数显示为 $\beta-3$，较大素数则为 $\beta-2$。同页的共同指数描述和后页的数值例子指向同一指数 $r=\beta-2$。未能再次读取该页的原版图像，故不判定是排版还是转录问题。在归属上把共同指数构造完整计入前作。本项目用 `x+1=4R`、`3y=4R+1` 独立验算。任何版本的文字偏差都不作为创新点。
6. 李建、廖群英、赵博、李翼羽，[《关于几类特殊的 near-perfect 数》](https://doi.org/10.3969/j.issn.1001-8395.2015.04.005)，2015 年，38(4)，497–499。[题录](https://www.oalib.com/research/4792008)与下项论文的引言及文献 [4] 可交叉定位。后者回顾了奇部为两个偶次素数幂的情形，并提及两个指数均为 2 时的一项排除。未取得该文完整原文，不能排除更多交叠。
7. 李建与廖群英，[A special class of near-perfect numbers](https://just.ustc.edu.cn/article/pdf/preview/2017-11-906.pdf)，2017 年，47(11)，906–911。[期刊页](https://justc.ustc.edu.cn/article/cstr/32290.14.j.issn.0253-2778.2017.11.004)。定理 1.1–1.2 研究 $2^{\alpha-1}p_1^2p_2^2$ 的多种冗余因子，并给出部分情形的等价判据。定理 1.3 改变了主方程中的倍数。不能把已知特例的排除算作新成果。
8. [2020 年的计数论文](https://doi.org/10.4064/aa180821-11-10)、[2023 年的特殊数列研究](https://doi.org/10.1017/S0004972723000072)、[Aryan 等的两个冗余因子问题](https://arxiv.org/abs/2310.01305)、[Fearon 等的两素因子分类](https://arxiv.org/abs/2508.06651)和[强伪完全数研究](https://arxiv.org/abs/2609.36068)分别涉及计数、数位或数列限制、不同的约数删去规则等。本文只删去一个正真约数。

## 逐项比较

| 主张 | 最近结果、差异与保留意见 |
|---|---|
| `necessity`、`classification` | 2015 年定理 2.1(1) 是重要先例。在其先验平方自由的范围内，旧判据已经给出参数化条件。本项目从任意两个奇素数幂出发，在 $D\ge2048$、$D\le U$ 时强迫指数均为 1，进一步强迫唯一的共同指数形式。没有排除从旧参数判据另推出其中平方自由部分的可能。 |
| `construction` | 归属 Li–Liao。此处补足从显式整式到原始见证及准确素因子数的机器证明。 |
| `unique_large`、`square_bound` | 直接来自主分类及旧的有界商定理。2015、2017 年工作已与部分指数型相交。本次未查到在全体有奇素数平方因子的三素因子短商解中同时去掉指数和素数上界的同一界。 |
| `short_iff`、`renChen_three` | 旧构造提供共同指数与近完全数的联系。反向控制依赖必要性分类和有界商定理。`LongFinite` 仍为待证命题。没有声称从共同指数有界单独推出完整猜想。 |
| `gcd_control` | [已有归约](https://github.com/QingCaiA/near-perfect-limits/blob/88b71da28ca7eb99d13d92c3c7d012da26cdc6fd/Near/Quotient.lean) 研究 $\gcd(n,2D+1)$。新条件涉及 $\gcd(2U-1,2D+1)$。二幂的周期与最大公因数关系是经典工具。本次未检出同一条件下的 1、3 限制和 $2U-1\mid3m$ 的组合。 |
| `even_mersenne`、`squarefree_bound` | 先例包括两素因子的梅森构造和基础库的商分类、最小素因子下界。此处 $k$ 可为任意至少 3 的整数，$D,U$ 同时可变。$U<2D^2$ 是严格限制。并未解决 $U$ 任意大时的一般平方自由情形。 |
| `twoPart_control`、`rigid` 与证明方法 | [Amdeberhan、Moll、Sharma 与 Villamizar，2020 年预印本，定理 1.1](https://arxiv.org/abs/2007.03088)给出一般约数和的二进赋值公式。几何和配对、二进赋值、余数、因子分解和丰度估计皆有先例。本证明利用两个大奇因子须共享另一个奇素数这一限制，去掉指数变量对二幂整除界的影响，随后从 $4R<LC\le4R+24$ 和同余关系确定两个底数。未检出相同的整套论证，不主张单个方法首次出现。 |

共同指数问题还须与 1989 年 Bateman–Selfridge–Wagstaff 的新梅森猜想区分。[Wagstaff 2025 年论文第 2 节](https://cs.uwaterloo.ca/journals/JIS/VOL28/Wagstaff/wag14.pdf#page=2)把更大指数不再同时满足多项条件列为启发式预期。通常的“三项中两项推出第三项”陈述并未给出指数上界。对照 [OEIS A107360](https://oeis.org/A107360)、[A181595](https://oeis.org/A181595) 及 [A181701](https://oeis.org/A181701)。本项目没有根据已知指数表推出有限性。

## 检索和形式化核对

* 原文和索引检索使用 near-perfect / near perfect numbers、redundant / omitted divisor、three distinct prime factors / divisors、even、odd part、power of two、squarefree、abundancy index、2-adic valuation of sigma、Mersenne / Wagstaff pairs、New Mersenne conjecture、$\sigma(n)=2n+d$、$2^{\alpha}p^bq^c$、$2^{\alpha-1}p_1^2p_2^2$、近完全数、near-perfect 数、冗余因子、不同素因子及中英文作者名。复核了旧项目的 [查新记录](https://github.com/QingCaiA/near-perfect-limits/blob/88b71da28ca7eb99d13d92c3c7d012da26cdc6fd/PRIORITY.md)，没有把它作为独立证明。
* 用 DOI 读取 Semantic Scholar 的引用标题和标识，Ren–Chen、Yanbin Li–Liao、Tang–Ren–Li 分别返回 19、7、13 条原始记录，含重复项与不同版本。逐项筛题并回查相关论文。2017 年论文的该接口未返回记录。Crossref 和 OpenAlex 覆盖不同，OpenAlex 对 Ren–Chen 给出 21 条引用计数，但批量读取被限流。没有将不同索引的计数相加，也未逐页核对所有引文。
* GitHub 公开代码检索在发布前进行。限定 `extension:lean`，组合 `"near-perfect" "divisors"`、`"near-perfect" "Wagstaff"`、`"RenChen"`、`"near-perfect" "Mersenne"`、`"near perfect" "abundancy"`、`"IsNearPerfect"`，原始命中数依次为 31、0、0、7、0、11。命中数会变，且含图匹配等同名题。按相关性检查标题和部分具体文件。
* [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/c57232b1d2639ee9499fc5db73715c46f6a25add/reductions/mo-235733.R1.lean) 的归约使用全体近完全数有限的更强假设，目标涉及超过四个素因子。[Formal Papers](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/ArithmeticFunction/NearPerfect.lean) 定义按删去因子数量推广的谓词。[Atlas Lean](https://github.com/facebookresearch/atlas-lean/blob/0593a9fa66db90962fc0bd182e294bbd88eaed47/MathlibExt/NumberTheory/NearPerfectTwoPrimePower.lean) 研究 $2p^a$ 的推广条件。[OddPerfect](https://github.com/Rob1Ham/odd_perfect_number/blob/0ec0041d82bcecebca8c856e9bd4f34e8ae20c2c/OddPerfect/NearPerfect.lean) 包含奇数平方性质及具体例子。所核对文件没有给出这里的共同指数等价。
* 依赖 `near-perfect-limits` 的 [固定提交](https://github.com/QingCaiA/near-perfect-limits/tree/88b71da28ca7eb99d13d92c3c7d012da26cdc6fd) 已在空构建目录重编，其声明也在本次审计内。原始定义、素数幂乘法、旧分类、`overlap_iff`、`cap` 和已有归约全部按继承结果处理。

**局限。** 公开题名、引文、预印本和代码索引会有漏检、转录错误及更新延迟。部分学位论文、中文原刊和未公开材料无法全面核对。上面的差异说明只是检索所见。数学结论的全球优先权、证明方法的优先权和首次形式化均未确证。Lean 的验收针对形式化命题本身，不代表同行评审。
