# 定理与证明对应表

[逐项声明](verification/statements.txt)中先展开基础定义和本项目 6 个定义，再输出 27 个公开定理的完整类型和传递公理。下表中的本项目名称均在 `Branches` 命名空间。每个表项涉及的私有引理和自动生成常量均在[全量审计](verification/axioms.txt)范围内。

## 读法与输入

`Near.Witness n d` 要求 $0<d<n$、$d\mid n$ 以及正约数和为 $2n+d$。`Near.IsSigma` 要求列表无重复、成员与约数双向等价、总和正确。`Near.Prime` 采用下界 2 与欧几里得整除性质。`Near.OmegaLE` 用长度至多为给定值的列表覆盖所有素因子，`Near.OmegaEq` 取最小覆盖长度。`Near.RenChen k` 表示存在依赖于 $k$ 的统一自然数上界。`n/d` 是自然数除法，见证条件保证整除。

| 结论或步骤 | Lean 入口 | 证明位置与范围 |
|---|---|---|
| 三素因子，$R=2D\ge4096$ 的充要分类 | `classification` | [主文件](Branches.lean)。左侧 `Short` 明确要求 $D\le U$。右侧 `Pair` 同时要求两个素数及两个等式 |
| 去掉奇指数限制的必要性 | `necessity` | [Classification](Branches/Classification.lean)。`twoBases` 从覆盖列表提取两个正指数，`cover` 给出添回 2 的上界 |
| 已知族的逆向验证 | `construction` | [Classification](Branches/Classification.lean)。直接构造约数和、真约数、恰好三个不同素因子和精确商 |
| 同一大商的唯一性 | `unique_large` | [主文件](Branches.lean)。比较两次分类所得的线性关系，同时确定 $n,d$ |
| 三素因子，奇素数平方整除时的界 | `square_bound` | [主文件](Branches.lean)。大商被排除，小商调用 `Near.quotient_bound`。没有 $U<2D^2$ 限制 |
| 整段 $D\le U$ 的有限性等价 | `short_iff` | [主文件](Branches.lean)。`ShortFinite` 与 `PairFinite` 双向证明，后者仅量化素数对及其共同指数 |
| 整个三素因子问题的归约 | `renChen_three` | [主文件](Branches.lean)。`LongFinite` 保留 $D>U$ 的全部三素因子见证 |
| 任意 $k\ge3$，$4\le D\le U$ | `gcd_control` | [General](Branches/General.lean)。`shortData` 和 `oddCancel` 将见证化为整除条件，给出 $\gcd(2U-1,2D+1)$ 和 $2U-1\mid 3m$ |
| 任意 $k\ge3$，$32\le D\le U<2D^2$ | `even_mersenne` | [General](Branches/General.lean)。`largeBase` 强迫素性，输出平方整除和精确偶指数分解 |
| 任意固定 $k\ge3$，平方自由奇部的界 | `squarefree_bound` | [General](Branches/General.lean)。假设 $D\le U<2D^2$，仅对 $D\le31$ 借用旧界 |

## 算术引理

| 公开入口 | 核心步骤 |
|---|---|
| [`cancelOdd`、`powCompare`、`powDvd`、`parity`、`splitEven`、`twoPart_control`](Branches/Valuation.lean) | 奇数消去、二幂比较、配对求和。私有引理 `consume` 排除两次连续出现过大的奇因子，限制 $T$ 的整除关系 |
| [`smallGcd`、`powerOnly`、`support`、`oneBase`](Branches/Factors.lean) | 4 的最小正周期，素数幂约数分解，一个底数的排除或确定 |
| [`rigid`](Branches/Rigidity.lean) | `errorBound` 控制误差，`noExtra` 排除额外因子，`dropSmall`、`lock`、`aligned` 确定 $x+2=3y$ 或交换后的关系 |
| [`bounds`、`Interval.flip`、`noSingle`、`forcePair`](Branches/Ratio.lean) | 双边估计与下端等号，`gap` 排除单底数，`ceiling` 和二幂离散性迫使两个指数为 1 |
| [`pair_arithmetic`](Branches/Pair.lean) | 汇总两底数算术条件。这里有 $x,y\ne R+1$ 的假设，`necessity` 在原始见证上证明并消去它们 |

## 继承的部分与复验

基础仓库锁定在 [88b71da28ca7eb99d13d92c3c7d012da26cdc6fd](https://github.com/QingCaiA/near-perfect-limits/tree/88b71da28ca7eb99d13d92c3c7d012da26cdc6fd)。直接使用其中的约数和分解、`short_classification`、`overlap_iff`、`short_prime`、`odd_divisor_bound`、`lower_equality` 及 `quotient_bound`。这些结果及 `cap` 公式不计作新增贡献。

[复验程序](verify.py)在临时空目录中重新检出依赖，检查没有预存的项目 `.olean`，然后执行[构建](verification/build.txt)、[声明输出](Statements.lean)、[常量审计](Audit.lean)及[空内核重放](verification/replay.txt)。`--fresh` 针对导入所有证明模块的 `Branches`。Lean 自带的 `leanchecker` 将导入环境的常量交给空内核重放。`Audit.lean` 的命令只遍历环境，不被证明文件导入。日志中 773 个定理常量包括编译器生成的辅助声明。完整检查覆盖 807 项常量，其中新增 335 项。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。

[本项目输入摘要](verification/sha256.txt)和[基础库摘要](verification/dependency.txt)均按 LF 规范化。运行时间及构建调度顺序可能变化。无需数值试验、外部素性判定或预生成的证明表。
