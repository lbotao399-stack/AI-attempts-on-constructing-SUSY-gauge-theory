# E6 cutoff 与原构造 L3 不兼容：独立复核

最后核对：2026-12-02。范围：Issue #138 / PR #274 的 elementary L=3，主任务输入 c64603920bde112039193f27b9392c11a34f9faa；本报告仅复核 E6 pre-L 入口，不重证有限源提升。GitHub 全程只读；仅新增本报告。下文是独立数学及来源审查，未执行 Lean 编译。

**结论：原 E04→Room.max_prices→Peak.scopes 构造的 witness 严格满足 A_max>2√d，因此 L=3 的 Goals.fine 对任何 τ>0 都不能成立。** 原 scopes 的线性 cutoff 确实可以收紧为平方根 cutoff，但这一改进不能挽救该 witness。此结论针对来源中的具体构造；不声称所有更精细的 Maximum witness 都满足同一下界，也不声称原物理 blocking step 不可能。

## 1. 固定来源及传递链

October pin：yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464。November QCD donor pin：yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7。

直接读取两 pin 后，以下对应文件具有相同 Git blob（QCD 路径多一个 proof/）：

| 文件 | blob |
|---|---|
| YM/Work/E04.lean | 709863fc47e757070c84c05275910e1a2879a853 |
| YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Room.lean | 0abc712b26df9b65fc48c350a3ba73a301a5b5c8 |
| YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Peak.lean | 616813ff455ba34cf04fbe169bf3895356d487fa |
| YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean | 57db92d25ccd61b2dffc19ffe46482048f269e44 |
| YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Quotation.lean | c869256627bd67b0279b22b431c4cb43f621490d |

这核实了与本结论直接有关的构造链仍由 QCD donor 保留；没有以别处的 Runnel/Pack 接口替代实际 E6 admission。

[QCD E04 205–215](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Work/E04.lean#L205) 定义

\[
\operatorname{cap}(a)=(|\mathrm{PlaqAxes}|+1)a.\mathrm{paths}+\sqrt{a.\mathrm{clip.direct}},
\]

并证明 cap(a)>0 以及 cap(a)≥√(a.clip.direct)。[同文件 282–287](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Work/E04.lean#L282) 令 A₀=cap(P.top)+cap(P.below)，返回

\[
A_{\max}=2A_0(1+C),\qquad C>0.
\]

[Room.max_prices 95–108](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Room.lean#L95) 在 101 行调用 Work.E04.answer，102 行原样返回该 A。[Issue 100–106](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean#L100) 随后将其传给 Coat.scopes。

设 d=P.top.clip.direct>0，s=√d>0。由于 cap(P.below)>0 且 cap(P.top)≥s，得到 A₀>s，继而 A_max>2s。此下界不需要 PlaqAxes 的具体基数，不需要 SU(2) 的数值 d，也不依赖 β 或源半径。

## 2. Goals.fine 的精确条件和严格冲突

[Peak 63–68](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Peak.lean#L63) 要求 τ>0 和

\[
\frac2s\left(\frac A{L^2}+\tau\right)<\frac14.
\]

对任意预先给定 A>0、L>0，存在这样的 τ>0 当且仅当 A<L²s/8。充分性可直接取 τ=(s/8−A/L²)/2；必要性由删去正 τ 得到。于是 L=3 时精确必要充分条件为 A<9s/8。

但原构造给 A=A_max>2s，因此在 L=3 上，对任何 τ>0，

\[
\frac2s\left(\frac {A_{\max}}9+\tau\right)>\frac49>\frac14,
\qquad\frac49-\frac14=\frac7{36}>0.
\]

这证明原构造的 fine 门直接失败。增大 β、等待 x→∞、增大 W、改变 source proof subradius 都不进入这个不等式，不能修复它。用更小但仍为正的 τ 也不能修复。

## 3. 可证明的 cutoff 改进及其边界

[Peak.scopes 71–86](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Peak.lean#L71) 固定 τ=s/32，选择自然数 n>A/τ=32A/s，再用 L≥n 推出 A/L²≤τ。

固定这个 τ 时，fine 的精确条件是

\[
L^2>\frac{32A}{3s}.
\]

因此可重新证明 scopes，选 n=⌊√(32A/(3s))⌋+1，而不经过原线性阈值。这个公式的严格加一不可随意删去：等号时 fine 仍不成立。L3 的固定-τ 条件为 A<27s/32。

若保留原中间界 A/L²≤τ，只把线性推导改为平方推导，可选满足 n²≥32A/s 的 n；这是另一个有效但较弱的改进。它不应与 fine 的精确阈值混同。

对原 witness，A_max/s>2：

- 原线性选择 n>64，故 n≥65。
- 固定 τ 时 fine 左侧严格大于 4/9+1/16=73/144>1/4，精确平方阈值要求 L²>64/3。
- 允许任意 τ>0 时仍要求 L²>16，故整数 L 至少为 5；这里只是必要下界，未证明 L=5 足够。

这组结果说明平方根改进有实质作用，但无法回到同一 elementary L3。把步长改为更大 odd L 会改变本任务固定的 fermion schedule，不在本审查授权范围内。

## 4. 其他门和结论范围

Peak 的 noise 条件为 W>2(A+τ)/√p，p=P.bind.penalty>0。对于已经满足 fine 的 A、τ，W 后置趋于无穷可以满足它；它没有产生独立的 L3 数值冲突。其余 Goals 条件只是 A>0、W>0、τ>0。真正阻断本 witness 的是 fine。

[Issue 94–106](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean#L94) 另合并 Grant.order、Coat.scopes、recommends 三项 cutoff，并返回 N+n+M。这个相加可在重证时改为 max(N,n,M)，因为下游只分别使用各项≤L；这也无法修复本报告的 fine 冲突。

[October Grants 52–68](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Grants.lean#L52) 将 Grant.order 的 cutoff 接到 (grants P).precedes；[Quotation 47–59](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Quotation.lean#L47) 将 recommends 的 cutoff 接到 Raw.inherit_bills；后者经 [Receiving 138–148](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Receiving.lean#L138)、24–28 接到 Fees.exponent。这里只定位依赖，没有声称这些门在 L3 已通过或必然失败。

**可接受的下一步**需要替换粗糙的 common A_max 构造，单独证明实际 fine-guide 界 ‖guide‖≤(A_φ/L²)t 中、除以 L² 之前的 A_φ<9√d/8（保留固定 τ 时为 A_φ<27√d/32）。若直接写成 ‖guide‖≤a_φ t，则门限分别是 a_φ<√d/8 和 a_φ<3√d/32。还必须同时重新核对另外两门；或构造不依赖此 Goals.fine 的实际 L3 acquisition。仅引用原存在性定理、优化同一 scopes 数学估计或再次证明有限源提升，都没有完成这个步骤。

## 5. 验证与精确声明

直接读取 pinned October 与 QCD 文件，逐行核查 witness 传递，并对五个直接相关文件的 Git blob 作来源对应比较。独立推导严格不等式；BigInt 精确交叉乘积检查 4/9>1/4、73/144>1/4、32×2=64、8×2=16 及 L3 阈值 27/32、9/8，全部通过。没有以浮点近似替代门限判断，也没有声称运行了 Lean 或测量了物理 Haar posterior。

“n≥65”与“A_max>2√d”是已展示构造路线的数值性质；原 ∃A、∃n 定理的类型本身不宣称所有可能 witness 都满足这些下界。本报告不把这条路线的冲突升级为原法则或其他证明路线的不可能定理。完整 C15 / Issue #138 仍未关闭。

## 6. 最终主稿复核

独立读取最终主稿 e6_l3_cutoff_audit.md，并检查 verify_e6_l3_cutoff.py 的实现；随后在本任务目录实际运行 `python -I -B outputs/verify_e6_l3_cutoff.py`，exit 0，得到 **2370 项整数/有理数检查全部通过**。脚本使用 Fraction 与整数平方根，正确处理严格端点，并包含 A/√d=1 可在重新选择 τ 后允许 L3 的负控；没有以有限枚举替代一般解析证明。

主稿的构造链、A_max>2√d、L3 冲突、n≥65、平方根 cutoff 和 sum→max 局部改进，与本报告独立核查一致。特别核对主稿 §6：其 fine-guide 目标是直接证明 ‖guide(p)‖≤a_φ t、a_φ<√d/8，再选择 0<τ<√d/8−a_φ；若以 A_φ/L² 表示，在 L3 上等价 A_φ<9√d/8。该目标在数学上是 fine 分支的充分数值入口，主稿明确标为尚未完成，并明确要求保留 ready 的其余供应、原域、原 primitives/masks/flags 以及另两项 cutoff。因此没有把一个改进常数条件写成已获完整 admission，也没有扩大为物理不可能结论。

最终审查结论：**通过本次 cutoff 来源链、精确算术与结论范围审查**；L3 替代 admission 仍未证明，未作 Lean 编译验证。对主稿额外引用的 Beam/Runnel 供应接口，本轮最终复核只检查其与本结论的逻辑边界，没有另行重跑那些供应定理。
