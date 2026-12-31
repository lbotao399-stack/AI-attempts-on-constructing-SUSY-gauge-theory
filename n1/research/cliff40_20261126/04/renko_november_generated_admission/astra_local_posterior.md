# 真实局部 posterior moment：单缺陷曲率障碍与精确热噪声下限

最后核对：2026-12-02。Issue #138 / PR #274，数学输入固定为 `c64603920bde112039193f27b9392c11a34f9faa`。本次规则直接读取当时 GitHub 的 `main` 分支文件，blob 记录见独立来源审核；PR base 为 `main@2bc49aaff6fcbe8e9540c05a3938772989327073`，不把该 PR base SHA 认作当前 main SHA。Issue assignee 是 Renko6626；操作者为委托本聊天的用户，不据此重认领任务。实际贡献：主 Codex 提出单 link 曲率障碍、`Z*(0)` 改进和有限 `β` 常数；原生 `gpt-6-astra`、`reasoning_effort=ultra` 子代理独立推导复核这些结论，并推导本稿精确 root-orbit moment 下限；另由独立 `gpt-6.1-sol` 审核数学与来源。主整合为 Codex。本稿没有 GitHub 写入、既有项目或配置修改，也没有评分或 credits 操作。

**结论。** 一般稀疏缺陷外的局部上界尚未闭合，但可以在原模型实际允许的参数上证明明确的局部 moment 障碍：仅一个非中心粗 link 的固定缺陷，在固定正且较小的原 penalty 下，会使某个相邻粗 plaquette 的四条边中至少一条具有不随低温消失的 root-link mismatch。对 `p=1/2304`、一个 `iσ₃` link 和显式充分大的有限 `β`，该二阶矩至少 `49/256`，严格超过前任务条件 `(P)` 的 `1/432`。这说明不能把缺陷本身包含在全部 good blocks 中。它没有否定缺陷之外的 `(P)`、有限坏区定理或实际 next-pin gap。

另有真正逐边、完全体积一致的辅助必要条件：原 posterior 总满足

\[
\mathbb E_{\nu_{V,m}}\|W_b(U)-s'_b\operatorname{Ad}(V_b)\|_{\rm op}^2
\ge \frac{3}{1+2\beta p}.
\tag{T}
\]

它来自同一完整 tagged posterior 的一个 root gauge orbit；已有来源采用过该 orbit 机制来证明质量 gap。本稿只把 `(T)` 作为精确的 local-moment 必要条件，不把已有 orbit 路线重新申报为新的 gap 证明。

## 1. 原对象及实际参数域

固定原 first bare elementary `L=3`、`W=0`、原 patch order `J`、原 `p>0`、合法 Branches receipt、全部 site/bond tags、Haar 积分、AP seam 和所有物理源。全部环面满足 October 的整除、非退化、checkerboard 和 nonwrapping margin；取任何一个这样的有限环面，记细格 sites 数为 `N_f=3^4N_c`。原 `KernelChoices` 对 penalty 要求正值；下文的小正 `p` 没有替换 kernel 或去除 tags。若使用某个附加 chart receipt，还必须独立检查它的全部条件。

在原共同 bare 区间

\[
|m|\le1/2592,\qquad \gamma=1/108,
\]

令

\[
M_U(m)=D_W(m,U)+Q_U^TQ_U,
\qquad
f_m(U)=3^{-6N_c}\frac{\operatorname{Pf}(C_fM_U(m))}{\operatorname{Pf}(C_f)}.
\]

来源已证明 `Re M_U(m)≥γI`、原定向 `f_m>0`，及

\[
3^{-6N_c}\gamma^{6N_f}\le f_m(U)
\le3^{-6N_c}10^{6N_f}.
\tag{1}
\]

这里没有取 Pfaffian 绝对值。取 `m=0` 即可得到下文的具体反例输入；更紧的 mass admission 只需取交集。

定义真实同质量作用量和 normalized law

\[
S_V(U,k)=S_W(U)+p\sum_b\operatorname{price}(V_bP_b(U,k)^{-1}),
\qquad \operatorname{price}(g)=\tfrac12d(g,I)^2,
\]

\[
d\nu_{V,m}
=Z_V(m)^{-1}e^{-\beta S_V(U,k)}f_m(U)
\operatorname{likelihood}(U,k)\,dU.
\tag{2}
\]

`d` 是 fundamental SU(2) operator chord。原 noise normalizer 与 `U,k,V` 无关，已从 numerator/denominator 精确消去。`P_b` 是原 predictor；它没有被 root transport 替换。原 literal likelihood 对全部 tags 求和等于一。

`W_b(U)` 是对应细格 embedded roots 之间长度 `L=3` 的 straight signed adjoint transport。记

\[
\tau_b(V,m)^2
=\mathbb E_{\nu_{V,m}}
\|W_b(U)-s'_b\operatorname{Ad}(V_b)\|_{\rm op}^2.
\tag{3}
\]

该量正是前任务 `conditional_bad_radius.md` 条件 `(P)` 的左端。它不是 predictor noise 的 forward-sampling moment，始终使用固定目标 `V` 的 posterior。

零源 retained quadratic 仍为原物理
`D_out=Eν 3(I−Q_U M_U⁻¹ Q_Uᵀ)`。本文不改变完整 Berezin push，不删除 mixed/source/contact 或 generated interactions，也不把平均后的完整输出声明为 Gaussian。

## 2. 完全局部的热噪声下限 `(T)`

选一条粗边 `b` 的端点 `X`。在 cell `X` 的所有 fine sites 作同一个 `g∈SU(2)` gauge transformation，其他 fine cells 保持 identity。这个变换的 coarse root gauge 仅在 `X` 为 `g`。

原 Wilson action、Pfaffian 和同一个 tag 的 likelihood 全部不变；literal covariance 给
`P_{XY}→g_XP_{XY}g_Y⁻¹`，root transport 同样变换。`Q` 的细、粗两端都按原规则变换，所以 `QᵀQ` 与 `M` 作 fine unitary conjugation；实 adjoint gauge matrix 的 determinant 为一，原定向 Pfaffian 不变。AP signs 是固定 scalar，不参与 color rotation。

在完整积分中插入一个 probability Haar `dg` 并作上述换元，明确使用的 augmented joint 是

\[
d\rho(U,k,g)=Z_V(m)^{-1}f_m(U)\operatorname{likelihood}(U,k)
e^{-\beta S_V(U^g,k)}\,dU\,dg.
\tag{4a}
\]

对每个固定 `g` 作 `U'=U^g` 的 Haar-preserving 换元，即见其 `U'` pushforward 恰是 `(2)`；其总质量为一。这里没有把 `ν(U)⊗dg` 直接推出去当作原 posterior。固定未旋转的 `(U,k)` 后，`g` 只出现在与 `X` 相接的至多八个原 noise factors 中；八条互异 incident bonds 来自原非退化 period 条件。零 likelihood 的 fibers 仍为零，不除以任何单个 tag 权重。

将 `g` 写成单位四元数 `q∈S³`。每个 incident fundamental trace 是 `q` 的实线性函数，系数向量范数为一，故 conditional orbit density 为

\[
\frac{e^{h\cdot q}}{\int_{S^3}e^{h\cdot q}\,dq},
\qquad H:=|h|\le8t,\quad t=\beta p.
\tag{4}
\]

对选定边存在由 held variables 决定的单位四元数 `a`，使其 squared adjoint mismatch 恰为

\[
e_b(q)^2=4[1-(q\cdot a)^2].
\tag{5}
\]

这使用 `||Ad(q)−I||op²=4(1−q₀²)`，而非将 adjoint 与 fundamental chord 混同。

取坐标轴平行 `h`，记 `x=q₀`，`A(H)=E_H x`。其一维 Haar 密度正比
`(1−x²)^{1/2}e^{Hx}`。轴向 second moment 是最大的：轴外三个 second moments 相等为 `(1−E_Hx²)/3`，而 `E_Hx²≥1/4`。后一个不等式来自将 even Haar marginal 按 `cosh(Hx)` 重加权；`x²` 与 `cosh(Hx)` 同序，协方差非负。

因此对任意 `a`，

\[
E_H e_b^2\ge4(1-E_Hx^2)=\frac{12A(H)}{H}.
\tag{6}
\]

等号中的积分分部是对
`(1−x²)^{3/2}e^{Hx}` 求导后积分，端点为零，得到
`H(1−E_Hx²)=3A(H)`。`H=0` 时 `(6)` 按连续值为 `3`。

为给出不含特殊函数的常数，微分 `A=Z'/Z` 得

\[
A'=1-A^2-3A/H.
\]

令 `l(H)=H/(H+4)`、`F=A−l`，直接整理得

\[
F'+(A+l+3/H)F=\frac{5H}{(H+4)^2}\ge0.
\tag{7}
\]

乘积分因子 `H³exp(∫₀ᴴ(A+l))` 并由 `F(0)=0` 积分，得 `F≥0`。于是

\[
E_H e_b^2\ge\frac{12}{H+4}
\ge\frac{12}{8\beta p+4}=\frac3{1+2\beta p}.
\]

再积分 held variables，即证明 `(T)`。全证明只使用一个 root 的 orbit，没有假定 posterior sites 独立、没有按 sector 另归一化，也没有使用全局平坦性。

若任何一条 good edge 要满足 `(P):τ_b²≤1/432`，必要条件为

\[
\boxed{\beta p\ge1295/2.}
\tag{8}
\]

这是有限温度必要条件；固定 `p>0` 的低温极限中它不阻止 `(P)`，故下节另证明固定曲率引起的障碍。

## 3. 一个有限非平坦缺陷的局部曲率不等式

取一个远离所选 contractible coordinate patch 边界的正向粗边 `b₀`，置

\[
V_{b_0}=A\in SU(2),\qquad V_b=I\quad(b\ne b_0).
\tag{9}
\]

反向边由 inverse 定义。该 target 只有一个 link 缺陷；只有有限个相邻 plaquettes 非平坦。无需对整环面作小相位假设。令

\[
a=d(A,I),\qquad c=\|\operatorname{Ad}(A)-I\|_{\rm op}.
\]

具体选择一个真实下一层 centered `3⁴` block，以其中心为 `0`，在两个空间方向取 plaquette vertices `0,e₁,e₂,e₁+e₂`，并置 `b₀=(0,e₁)`。这四条边全部位于同一个实际 next block 的内部，故若该块被列为 good，前任务 `(P)` 必须同时覆盖它们。该 plaquette 记为 `q`，其边界四条粗边记为 `∂q`，其内部 `L×L` fine surface 有 `L²=9` 个 elementary faces，记为 `F(q)`。

对每个真实 history，unitary product telescoping 与 elementary nonabelian lattice Stokes 给出

\[
c\le\sum_{b\in\partial q}e_b(U)
 +2\sum_{f\in F(q)}d(U_f,I).
\tag{10}
\]

详细地，四条 root transports 的 product 就是该 `L×L` fine Wilson loop。它与 target loop `Ad(A^{±1})` 的 operator-norm 差不超过四个边误差之和。fine loop 可写成九个以树路径 conjugate 的 elementary holonomies 的有序积；`d(product,I)≤Σd` 与 `||Ad(g)−I||≤2d(g,I)` 给出第二项。保留全部 noncommuting conjugations，不用 Abelian Stokes。contractible loop 上 AP signs 的 product 为一。

在同一 `(2)` 下取 `L²` norm，并对九个 faces 作 Cauchy–Schwarz，得到

\[
c\le\sum_{b\in\partial q}\tau_b
 +2L\sqrt{2\,\mathbb E_{\nu_{V,m}}S_W}
\le4\max_{b\in\partial q}\tau_b
 +2L\sqrt{2\,\mathbb E_{\nu_{V,m}}S_V}.
\tag{11}
\]

这是真正固定 plaquette 的局部不等式。下一节只为构造实际 barrier 提供该单缺陷输入的能量上界；不把总能量平均直接当作单点 moment 上界。

## 4. 原 tags/Pfaffian 下的单缺陷有限温度估计

沿用来源 all-tag predictor 几何常数

\[
R=(J+4)L,\quad D_0=(8R+1)^2,\quad C_F=\max(2,\operatorname{alignCost}(P)),
\]

\[
C=L+128RD_0(C_F+1),
\qquad K=48+2pC^2/L^4.
\tag{12}
\]

对 `β≥1`，令 `d=β⁻¹ᐟ²`，在每条正向 fine link 的 identity 周围取 angle≤d 的 product Haar ball。每条 fine face chord≤4d；每条 root straight fundamental transport 离 identity≤Ld。来源 `coarse_lift_reference.md` 的原 frame/connector/predictor 比较对全部 tags 成立，所以每条实际 predictor 满足 `d(P_b,I)≤Cd`，包括 minimizing branch 和 axial fallback。

该 product ball 的 probability Haar measure 至少
`(d³/24)^{4N_f}`。其中 single-link SU(2) radial Haar density 为 `2sin²θ/π`，由 `sinθ≥θ/2` 和 `π<4` 得该保守下界。

在球上，唯一的 target defect 给

\[
S_V\le N_fKd^2+\frac p2a^2+paCd.
\tag{13}
\]

因为其余 pins 每个至多 `(Cd)²/2`，缺陷 pin 至多 `(a+Cd)²/2`；`4N_c` 个 pins 与 `6N_f` 个 faces 给出 `(12)` 的系数。

为避免不必要的因子二，定义同一 `m,f_m,p,J`、同一原 tag law 的辅助积分

\[
Z^*(s)=\int\sum_k\operatorname{likelihood}(U,k) f_m(U)
 e^{-sS_V(U,k)}\,dU.
\]

`s=0` 仅定义一个 compact auxiliary integral，无需将它当作另一个物理 stage 或要求物理 stage admission。精确有

\[
\mathbb E_{\nu_{V,m}}e^{\beta S_V}=Z^*(0)/Z^*(\beta).
\]

上界 `Z^*(0)≤3^{-6N_c}10^{6N_f}` 使用原 tags 总和为一。由 `(1),(13)` 和 Haar ball 下界，Jensen 给出

\[
\boxed{
\mathbb E_{\nu_{V,m}}S_V
\le E_\beta(a):=
\frac p2a^2+\frac{paC}{\sqrt\beta}
 +\frac{N_f}{\beta}
 \left[6\log(10/\gamma)+K+4\log24+6\log\beta\right].}
\tag{14}
\]

这里所有 normalized expectations 仍是原 `β` 下的同质量 law，未更换质量轨迹、Pfaffian 符号或标签。若质量随 `β` 变化，逐个 `β` 在 `(1)` 的共同区间内固定该质量再作上述辅助比较，常数仍统一。

合并 `(11),(14)`，得到实际有限温度的局部下界

\[
\boxed{
\max_{b\in\partial q}\tau_b^2
\ge\frac1{16}
\left[c-2L\sqrt{2E_\beta(a)}\right]_+^2.}
\tag{15}
\]

## 5. 固定正 penalty 的低温障碍及显式实例

固定任意一个合法有限环面，固定 `A,p,J`。由 `(14),(15)`，

\[
\boxed{
\liminf_{\beta\to\infty}
\max_{b\in\partial q}\tau_b^2
\ge\frac1{16}\left[c-2La\sqrt p\right]_+^2.}
\tag{16}
\]

该 lower bound 的数值与外部体积无关；但 `(14)` 给出的达到它所需的 `β₀` 依赖 `N_f`。因此 `(16)` 的量词是“每个固定合法环面上取低温极限”，没有宣称统一于 volume 的 `β₀`，也没有交换 thermodynamic 和 low-temperature limits。即便如此，它已经排除了一个声称对所有这些真实输入/volumes 都成立、且局部 moment 统一趋零的上界。

若 `A=exp(iθσ₃)`、`0<θ<π`，则

\[
a=2\sin(\theta/2),\qquad c=2\sin\theta,
\]

\[
\liminf_\beta\max_{\partial q}\tau_b^2
\ge\sin^2(\theta/2)
\left[\cos(\theta/2)-3\sqrt p\right]_+^2.
\tag{17}
\]

所以只要 `p<cos²(θ/2)/9`，任何固定非零的这个局部曲率都产生严格正下限；可以把 `θ` 取成任意小的固定正数。它不是只在 rough angle `π/2` 才出现的机制。纯中心 `A=−I` 的 adjoint holonomy 为 identity，本论证不对它声称正曲率下限。

取明确实参

\[
A=i\sigma_3,\qquad p=1/2304,\qquad m=0.
\tag{18}
\]

于是 `a=√2,c=2`。令

\[
\mathcal A=N_f[6\log(10/\gamma)+K+4\log24],
\quad
\mathcal B=\sqrt2\,pC+6N_f.
\]

对 `β≥1` 有 `logβ≤√β`，因此 `(14)` 的后两项至多
`B/√β+A/β`。显式选择

\[
\boxed{
\beta\ge\max\{1,(4608\mathcal B)^2,4608\mathcal A\}}
\tag{19}
\]

便有 `Eβ(√2)≤1/1152`。`(11)` 给

\[
2\le4\max_{\partial q}\tau_b+6\sqrt{2/1152}
=4\max_{\partial q}\tau_b+1/4.
\]

故

\[
\boxed{
\max_{b\in\partial q}\tau_b^2\ge49/256>1/432.}
\tag{20}
\]

`(18),(19)` 是有限参数上的原 posterior 结论，不依赖一次模拟或极限中未达到的数值。阈值十分保守，但全部有限且可计算；原几何可以先固定任何一个满足 margins 的有限环面，再选这样的 `β`。若实际 stage 对 `β` 另有 lower band，可一并增大 `β`。

`iσ₃` 的这个输入属于真实 compact posterior 的 rough 部分；不能声称它满足某个另附的 all-good Healthy 阈值。`(17)` 可处理小的固定曲率，但若实际 Healthy 阈值随 `β` 收缩，固定 `θ>0` 不会永远留在该 all-good 域，必须另外检查。

## 6. 本次证明覆盖和未覆盖的部分

1. `(T)` 是原 posterior 的逐边、任意 `V`、任意合法 volume 的真正局部 moment 下限。它直接保留原 tags、hard zeros 和 Pfaffian，并给 `(P)` 的必要温度条件。
2. `(15)–(20)` 证明有限、非平坦、固定强度缺陷在原允许的小正 `p` 下，不能拥有全部缺陷边都满足 `(P)` 的低温行为。`(17)` 还表明试图对任意弱但固定曲率证明完全不含 curvature 项的 vanishing moment 上界会失败。
3. 若把 `(20)` 中的 plaquette 邻域全部划入 deterministic bad set `B`，这些结论没有反驳前任务的有限坏区几何方案。稀疏 defects 外的实际 good-block `(P)` 仍待证明；不能从此 lower bound 推出 bad region 蔓延。
4. 没有证明 `D_out(V,m)+Q'(V)^TQ'(V)` 不可逆或没有 gap。局部 RMS supplier 是充分路线，其失败并非实际 pin 的反例。原 next elementary physical pin 仍是系数一的 `Q'ᵀQ'`，本稿没有改变它。
5. `(14)` 是用于真实 barrier 的 partition estimate，不能被当成一个体积一致的局部 moment **上界**；也没有用 total energy 除以 volume 后冒充 center face expectation。没有得到一般 arbitrary curved center 的闭合上界。
6. November donor `Bow.lean Plan.ballad/passport` 要求完整 Train、momentum、axis ranked real-part floor。本稿只检验 recipient 一个实际 posterior supplier；没有宣称 donor 全部条件、后续 generated interactions、完整 sources、complex locality、changing calendar 或 C15 closure。

## 7. 精确来源与验证边界

- 原 law、physical normalization、bare sign/gap 和 mass window：recipient pin 的 `next_pin_at_twisted_zero.md` §§1–2、4，以及 `signed_mass_composed_window.md`。
- 原 fixed-target RMS 对象与 deterministic-vector 比较：`n1/research/cliff40_20261126/09/actual_local_rms_bridge.md` §§1–3；原 all-tag 几何比较：同目录 `coarse_lift_reference.md` §2。前任务缓存这些辅助文件的 commit 为 `e4839f6c9cc57e21d0992fafc54f5c765ddc9d18`。
- 原 full tagged kernel：`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`，`YM/RG/Block.lean` 的 `frames/connector/prediction/likelihood/noise/chosen`，以及 `YM/Branch/Covariant.lean` 的同标签 gauge covariance。
- 已有 orbit 方法的边界：recipient `actual_two_step_massless_orbit_gap.md` §5、`signed_mass_composed_window.md`；它们引用的 prior root-Gibbs/vMF 机制不在本次重新申报。
- 前任务 `conditional_bad_radius.md` §3 中 `(P)` 的阈值为 `1/432`；本稿准确针对其 `W_b−s'_bAd(V_b)`，没有把它改成 predictor mismatch。

本稿的解析结论来自上述逐步证明。已独立读取并执行同目录 `verify_local_posterior.py`：285 项精确有理数检查全部通过，包含 `(7)` 的 ODE residual、thermal threshold、`49/256` 常数、central/noncentral 区别及四个 noncommuting `3×3` filling 实例和错误顺序的 negative control。它不采样真实 posterior，也不替代 Haar 积分证明。当前环境未找到 Lean/lake；本次没有 Lean 编译或形式化声明。独立审稿的实际结果由主整合单独记录，不在本稿预先声明通过。
