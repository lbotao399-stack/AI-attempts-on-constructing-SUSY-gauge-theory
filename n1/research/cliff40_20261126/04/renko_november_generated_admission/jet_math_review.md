# 有限 canonical source footprint 与 ordered mixed jets：独立数学审稿

最后核对：2026-12-02。状态：最终独立数学验收通过，限于主稿明确列出的条件与范围。

本审稿由独立 OpenAI Codex 子代理完成，属于内部 AI 数学审稿；不是外部人类审稿或 Lean 验证。任务为 Issue #138 / cliff40-04，Wilson–Majorana C15。人工负责人沿用 live Issue 的 Renko6626；只读核查时 PR #274 的 head 为 `c64603920bde112039193f27b9392c11a34f9faa`。没有进行 GitHub 写入。

核查材料：`frozen_chart_mixed_degree_20261201.md` §§1–4，`curved_plaquette_frame.md` §§2–5，`centered_physical_source_reference.md` §5，以及两篇 actual history/orbit 结果。已读提供的 AGENTS、November priority、COORDINATION、CONTRIBUTING。

## 审查结论

下述推导有效：在已经逐项支付全部 frozen scalar、retained、hot/cold 和 source 费用的固定 all-good chart 上，若实际 retained marker 半径满足 `R >= A²`，则局限在任意有限 canonical fine-site footprint T 的完整额外 Grassmann source family 可恢复到原始 source 半径，同时保留所有 χ 次数。曲基 frame transport 的系数、支撑、root 和 diameter 费用可明确计入；随后可以支付 ordered gauge / Grassmann jets。

这里的“完整”须明确限定为：T 内所有十二个 canonical η generators、全部 χ generators、全部由该有限源泛函定义的次数和接触项。有限 T 的估计彼此兼容，但费用随 |T| 增长，不给 T 遍及整个体积时的统一全源 Banach 界，也不构成不同体积间的相容极限。任意 rough-base chart、任意带 fine-gauge 系数的 nonlinear source 字典和所有 stage 的 C15 admission 均不能由本推导直接推出。

## 1. 次数吸收与原始半径

令 frozen 的非负逐系数 majorant 满足

\[
\sup_o\sum_{X\ni o}e^{w c_B(X)+\Lambda\operatorname{diam}X}
\sum_{n,m}R^n s^m\|L_{X;n,m}\|_{h,\rho}\le C,
\quad R\ge1,\quad0<s\le1.
\]

这里的 n 仅数 Δ multiplicity，m 数 η degree；这些标记及 near/far、hot/cold 原始归属必须一直保留。上述假设本身要求原始标量价格和 retained cold log fee 已在实际 R 重新报价。

限制算子 π_T 将 T 外 η generators 置零。它必须作用于共同 Haar 投影和同一个原始分母所得的物理泛函；T 取整套 fine sites，包含每站全部十二个坐标。因此 π_T 与站点 colour rotation 相容，且 π_Tπ_T' = π_T（T⊆T'）。π_T 保持 exterior algebra 乘法，故保持有限 nilpotent exp/log。M=12|T| 后，所有 surviving terms 的 m≤M。

含 k₁ 个 C₁、k₂ 个 C₂ 的项有

\[
d_\chi=2n+k_1,\qquad d_\eta=k_1+2k_2=m,
\qquad d=2n+2k_1+2k_2\le2n+2m.
\]

每个实际旋转 leg 以 K 支付系数 sup，且最多添加一个 native ball。令 A=max(1,K e^w)。直接对每个 (n,m) 多项式应用 substitution operator norm，得 transport 费用至多 A^(2n+2m)。这不需要从原始 root-sup 界推出更强的 subgrade-sum-before-root 界。

当 R≥A² 时，对所有 m≤M，

\[
A^{2n+2m}\le R^n s^m(A^2/s)^M.
\]

frame 支撑仍处于 halo₁(X)，故新 root 至多对应 81 个旧 root；diameter 增量至多 2。于是 transported 非参考部分 obeys

\[
B_T(w,\Lambda)
\le81e^{2\Lambda}(A^2/s)^{12|T|}C.
\]

完整 log 还必须加回 deterministic quadratic reference 的实际 supported price。若参考 price 为 H#，安全费用为 81 K² exp(2w+2Λ) H#。不能只因参考被减去就消去其 source/read/transport 费用。

关键前提：K 必须控制本次原始 weighted component norm 中所有会混合的 colour-radius ratios。采用逐项 sup 再求和时，来源论文给出的安全值是 K=6 max(1,ρ_max/ρ_min)，而点态 column norm 的 2√3 不可直接替代逐项 sup 常数。h 的 colour-radius ratios 同样需要纳入。

R≥A² 是实际 gate。若 R=min(1/t_f,ε_Δ/(eD_*))，它等价于所用两项都至少 A²，即 t_f≤A⁻²、eD_*≤ε_Δ A⁻²。固定几何和半径时可据原 retained late estimates 求出 late threshold；不能在 w、K、B 或冷包费用同时变化时无条件声称“β 足够大”已完成该 gate。

## 2. Complete read 与 anchor 价格

新增的 gauge reads 包含每个实际 target score link 的 W reconstruction stencil，以及每个 external rotating slot 的 frame stencil。来源图中，前者已在 score 的旧全读闭包内；后者使 support 至多扩大一层。所有 source derivatives 后仍保留这些 ancestral determining supports；删去一个 Grassmann generator 不许可删去其 frame 或旧 source 读位置。

令 gauge profiles 以实际 hit o 为 anchor，满足 ∥B_e∥≤t(1+d(e.1,o))^q，q≥0。在半 tube 内对每个支持分别截断 directions 到完整 read edges；由于该 label 只依赖这些 edges，这不改变其实际 ordered jet。每个参数采用

\[
r_j=\frac{\varepsilon}{4jt(1+\operatorname{diam}Y)^q}
\]

足以保持全部 j 个增量的原顺序并留在已支付 outer tube。故 j 阶费用为 (4jt/ε)^j (1+diam Y)^(qj)，j=0 时取 1。独立参数每个只微分一次，Cauchy 这里没有额外 j!；若目标范数定义为 divided jet norm，再按其定义除以 j!。

取未使用的 raw reserve 0<μ≤Λ，保留 Λ−μ，需支付

\[
S_p(\mu)=\sup_{d\ge0}(1+d)^p e^{-\mu d}
=\begin{cases}1,&p\le\mu,\\
e^{\mu-p}(p/\mu)^p,&p>\mu,
\end{cases}\qquad p=qj.
\]

该 raw reserve 与 native support/transport 的预算必须不同；不能将同一 native exponent gap 同时花两次。

若方向真正以另一 anchor a 定义，必须另外支付

\[
(1+d(a,o))^{qj},
\]

因为 1+d(e,a)≤(1+d(a,o))(1+diam Y)。这个费用不能用 support diameter 吸收。反例是把单链函数的 diameter-one support 平移到远离 a 的位置：以 a 定义的合法方向在该链的幅度按距离的 q 次方增长，而 support diameter 不变。若还要求把 a 添入 connected support，则须另加实际连接路径的 cover 和 diameter 费用；strict nonwrapping 亦需独立检查。

## 3. Ordered Grassmann contractions

原始 weighted exterior l¹ norm 中，对一串指定 components α₁,…,α_r，

\[
\|\partial_{\alpha_1}\cdots\partial_{\alpha_r}P\|
\le\left(\prod_i w_{\alpha_i}^{-1}\right)\|P\|.
\]

删除 occupied coordinates 的映射在 surviving masks 上是单射；符号模长为一，因此没有额外 r!。重复同一个 generator 时导数为零。任意 index-list 求和或 Grassmann direction 求和的费用必须按所定义的范数另外记入，不能误把逐 component 结论解释成免费求和。

当 gauge profiles 与 source variables 独立时，gauge differentiation 为偶 derivation，与 Grassmann differentiation 可交换；有序 gauge profiles 本身仍按原顺序保留。可以先对系数作 Cauchy，再作上述 contractions，完整混合价格为两项费用的乘积。χ 未截断，所以 χ contractions 也适用；η contractions 的所有站点需先包含于 T。

## 4. Nonlinear physical sources 的精确边界

在原始 Berezin 积分内对 exp(ηᵀλ) 使用原有左导数顺序，会精确重建任意 canonical λ monomial，包括重复、重合及 saturation contacts。使用原始 denominator D₀，先对 raw moment 作 insertion differentiation，再取 log，能保留 connected contact terms。直接对 canonical log 施加同一 insertion operator 一般错误。

但内部 gauge coefficient f(U) 不能从 gauge integral 中提出。因此“f(U)λ… 是 raw canonical derivative”只是一条 integrand identity；只知道已积分 canonical functional 的价格，不能据此给 f(U) 插入定价。clover/current、长 smear 或任意 gauge 字典需要各自真实完整 reads、representation/radius factors 与 coefficient envelope。若这些在原图中被加入 marked labels，可以再用该图的报价；若没有，只能声称精确 source 保留，不能声称该字典已得到数值 supported bound。

对常系数 canonical 多项式另有一个明确的有限-order 方案。设 L₀=π∅L，H_T=π_TL−L₀。H_T 每项含至少一个 T 内 η，因此其全局 weighted sum 可由 |parent(T)|·B_T 支付，无需对全局 χ 的 exp(L₀) 取 extensive norm。对 insertion operator T(J)，定义

\[
G(J)=e^{-H_T}T(J)e^{H_T},\qquad G(0)=1.
\]

若 Dτ=Σ_a τ_a Σ_I |c_{aI}|∏_{i∈I}ρ_i⁻¹，常系数 insertion exponential 给出 ∥G−1∥≤e^(2∥H_T∥)(e^Dτ−1)。在总 commuting source degree≤N 的 quotient 内，

\[
\log G=\sum_{k=1}^{N}\frac{(-1)^{k+1}}k(G-1)^k
\]

提供显式有限 connected source 价格。此为 Taylor-jet 结论，不需要也不声称完整 complex commuting-source polydisc 零点不存在。空间 connected support 可通过添入固定的 T hull 后支付；其真实 cover/diameter 不能省略。此补充方案尚需主稿选择是否采用，不能视为其已经完成的声明。

## 验证状态与剩余工作

本次实际进行了逐式数学核查、源文件读取和 live Issue/PR 只读核查。独立阅读并执行 `python -I -B outputs/verify_finite_source_jets.py`，退出码 0，共 142,066 项精确有限断言通过。检查覆盖次数吸收及其失败负控、保留同一分母的外代数 exp/log、三种 quartic contacts、完整 reference factorization、Grassmann 顺序与原半径 contraction、非交换 gauge order 和完整 stencil 几何。两个顺序下的 normalized gauge mixed coefficients 分别是 10/27 和 4/27，确实区分顺序。所有整数/Fraction 运算均为有限 algebra/geometry fixtures，不把它们解释成实际物理 Haar 积分或无限体积分析验证。

未调用 Lean、未运行完整项目测试、未声称任何新的 formal verification。主要结果是条件证明与明确反例，不把 finite footprint 的指数费用解释为 volume-uniform unrestricted source bound。

## 最终主稿验收

已逐式核对 `finite_source_curved_ordered_jets.md` 的式 (1)、(4)、(6)–(17)，并核对 `actual_curved_center_full_noise.md` §4 的相对固定中心几何。

1. 式 (1) 的 `81 exp(2λ) [A² H# + (A²/s)^(12|T|) C_log]` 正确。式 (4) 的 sum/sup 顺序没有被加强，transport 对已合并 (n,m) 使用最大物理次数即可。原 χ 次数均保留，原 reference 另付完整空间费用。
2. 采用已对完整 mixed-degree family 付费的旧 δ，再将该 δ 代入实际曲基相对中心 frame 几何是合法的；没有把 single-quadratic probe 的较大新 δ 擅自用于全源。实际 W* chart、Target.issue 的 side cutoff、same-primitive/full cold fee 和两次 fresh tree reserve 都仍是前提。
3. `R=min(t_f⁻¹,ε_Δ/(eD_*))` 的 gate 已写成 t_f≤A⁻² 与 eD_*≤ε_Δ A⁻²；没有把 late 可购条件写成任何既有 quote 已付清。
4. Ordered gauge jet 现按 `exp(z_jX_j)…exp(z_1X_1)` 的明确 mixed coefficient 定义；式 (14) 的 Hit 现明确为逐真实 root 定义方向允许集的正 label-sum norm。相对于固定远处 anchor 的额外 polynomial distance 费用，以及 connector 与 nonwrapping 费用，均有单独说明。
5. 式 (13) 的 Grassmann contraction、重复 generator 为零、微分后保留 ancestral reads 与 source anchors 均正确。式 (14) 用独立 raw reserve 支付 diameter polynomial，未重复花 native/tree 预算。
6. 式 (16) 的有限 S,T raw moment 价格 exp(NH_T) 由 source-root census 和 Banach algebra submultiplicativity 得到。式 (17) 明确限定为 globally bounded profiles；没有将 global raw polynomial norm 直接用于无界 polynomial-growth profiles。所有待微分 slots 先纳入 S,T 的顺序也已说明。
7. 主稿区分了 full canonical finite hierarchy 与未重新报价的 gauge-dependent nonlinear/current 字典：后者必须保留原 integrand marked insertion 的真实支撑与 envelope。它未以 endpoint、mass trace 或 longitudinal cancellation 替代完整 determining support。

因此，**接受主稿的有条件 actual curved canonical finite-read theorem**。这不是无条件证明某个具体 W* 已经获得全部原始 chart receipts，也不完成 arbitrary rough chart、无限增长 T 的统一 Banach 价格、后续 interacting incoming W、临界调谐、C15 全验收或 continuum/SUSY construction。本文在第 4 节给出的常系数 nonlinear insertion 补充方案是独立可选说明；主稿未采用它，不作为本次验收所必需的新声明。
