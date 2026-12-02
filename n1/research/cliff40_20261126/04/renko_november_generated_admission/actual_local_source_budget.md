# C15：原 tagged law 的有限源实际预算与非平坦局部重标定

最后核对：2026-12-02。任务 `cliff40-04`，Issue #138 / PR #274，Wilson–Majorana；现有负责人 Renko6626，归属不变。研究输入固定为 `c64603920bde112039193f27b9392c11a34f9faa`。本包由原生 OpenAI Codex 主会话推导，独立 Codex 上下文分别核查供应链、数学与精确计算；这是内部 AI 审查。仅写本任务 `outputs`，没有更改项目、GitHub、原物理模型、全局配置或科学评分。

**结论分两层。** 上一份有限源曲基定理所需的完整 rooted determining-support 预算，仍不能在 elementary `L=3` 上无条件实例化：原 E6 定理的 pre-L 几何入口尚无 L3 收据。把证明参数固定为 `R=A²` 后，新增 retained、有限源和 cold 费用可以在既有 admitted chart 内共同重付，但这不制造那个入口。

本次另给一个**已经作用于实际原 law 的结果**：任意 compact real coarse 中心，包括下文明确构造的非平坦局部曲基，在有限 bond 的复 ℓ¹ 邻域内，完整有限 canonical 源及有限 retained 读取窗口有原 `h,ρ` 半径的显式 moment、connected-log 和所有固定阶 ordered gauge/Grassmann jet 预算。该结果覆盖原 bare signed mass window，保留所有混合 contact 与 saturation，不需要 E6、proof source subradius 或 posterior 曲率矩估计。完整 source-degree 费用由显式偶分块多项式给出，窗口增长至多为阶乘乘指数。以同一真实中心的完整有限窗口 logarithm 作参考，还可把**整个窗口的源余项**压到任意指定正预算，并给出实际复半径。

这里“有限窗口 admission”严格指以上完整有限多项式及其局部解析费用；它不声称获得对所有 retained sites 统一的 rooted support catalogue。后一个要求仍 open。以下将两种 admission 始终区分。

## 1. 固定对象、源和接受标准

已读取当前 `main` 的 AGENTS、November priority、COORDINATION、CONTRIBUTING、研究入口与 obstruction register，以及实际 [Issue #138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/138)、[PR #274](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/274) 和最近交接。PR 的实际 head 与本任务 pin 一致。C15 原接受条件仍是同一完整 blocking step 的所有输出进入下一输入域，含完整源、协变性与相同 normalization；本包不满足整个条件。

使用上一份 unpublished finite-source curved ordered-jet packet (used only conditionally; not imported for the actual finite-window theorem) 的结论，但不重新证明其条件 source lift。其费用

\[
81e^{2\lambda}\left[A^2H_\#+(A^2/s)^{12|T|}C_{\log}\right]
\tag{1}
\]

属于完整 read-support 正 majorant。本文下文的普通有限窗口 coefficient norm 与 (1) 不同，不互相偷换。

固定原 first bare elementary `L=3`，incoming interaction `W=0`，temporal AP seam、全部 tags、Haar-normalized noise 和完整 canonical source map `F=I`。令

\[
\gamma=\frac{2}{L^3(L^2-1)}=\frac1{108},\qquad |m|\le\gamma,
\quad u=\gamma^{-1}=108.
\tag{2}
\]

这是原 bare fluctuation window，不是 critical mass tuning 结论。原矩阵
`M=D_W(m)+QᵀQ` 对所有 compact real fine fields 满足 `Re M≥γI`、`∥M⁻¹∥≤u`、`∥Q∥≤1`。其原取向 scalar multiplier

\[
f_m(U)=L^{-6V_c}\frac{\operatorname{Pf}(C_fM)}{\operatorname{Pf}(C_f)}>0
\tag{3}
\]

由原 quaternionic reality 和 accretive homotopy 得到；没有取绝对 Pfaffian，没有除以 `Pf(C_fD_W)`。这些输入见 [W5 open covariance (1), (11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md#L20)、[W2 reality and complete sources §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md#L148)。

因此，对每个 real compact target `V₀`，以下是实际正的**中间 conditional body law**：

\[
d\nu_0=\frac1{Z_0}e^{-\beta S_W(U)}f_m(U)
\operatorname{likelihood}(U,k)\,
\operatorname{noise}(\operatorname{prediction}(U,k),V_0)\,dU.
\tag{4}
\]

对所有原 tags 求和，保留原 normalization。`Z₀>0`。随后进行 coarse Berezin/gauge 积分时原 signed physical denominator 仍保留；本文没有为 terminal denominator 给下界。

在原 root-fixed forest disintegration 中，同一组 fine-site Haar rotations `g` 独立于 (4)，嵌入根与 retained slots 不旋转。所有乘积先用这**同一组** `g` 联合积分，再取 log。也可在未切片的原积分中直接证明下列恒等式。

## 2. 完整 source polynomial 的实际逐系数界

按原顺序 `Θ=(η,χ)`，记 `R_f=M⁻¹`，沿用完整 joint skew matrix

\[
\mathsf S=\begin{pmatrix}T&H\\-H^T&K\end{pmatrix},\qquad
T=-R_fC_f^{-1},\quad H=\sqrt L R_fQ^T,
\quad K=-LC_c(I-QR_fQ^T).
\tag{5}
\]

原 fixed-field exponential 是 `exp(Θᵀ𝕊Θ/2)`。特别保留 `−LχᵀC_cχ/2`、`ηχ` 和 `ηη` 三种项及它们的符号。[W5 (11)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md#L182) 是原 Gaussian identity；不是自行匹配的 covariance。

令 `G_g` 为 joint slots 上实际 orthogonal Haar action，`𝕊ᵍ=G_gᵀ𝕊G_g`。由 (2) 可选统一常数

\[
b=u+2\sqrt L\,u+L(1+u)=435+216\sqrt3<867.
\tag{6}
\]

以下可直接用有理安全值 `b=867`。只读取 fine canonical η、令全部 χ 为零时，可改用 `b=u=108`；只读取 retained χ 时可用 `b=L(1+u)=327`。这是对各主压缩的界，未变更源半径。

有限窗口 `\mathcal W` 由 retained sites `S` 的全部12个 χ 与 fine sites `T` 的全部12个 η 组成，也允许取其中具体坐标。设坐标数 `n`、`k=⌊n/2⌋`，保留原权

\[
w_i=h_i\ (\chi),\qquad w_i=\rho_i\ (\eta),\qquad w_i>0.
\]

令 `π_𝒲` 为在**实际 normalized whole polynomial 已定义后**将未测试坐标置零的外代数同态。这些窗口相容，`π_𝒲π_𝒲′=π_𝒲` 对 `𝒲⊂𝒲′` 成立。没有从物理模型删掉其余源。

每个 `|I|=2r` 的 fixed-field coefficient 是 `Pf(𝕊ᵍ_I)`。主压缩 operator norm ≤`b`，由 `Pf²=det` 和 singular-value bound，

\[
|\operatorname{Pf}(\mathsf S^g_I)|\le b^r.
\tag{7}
\]

因此实际 moment

\[
P_0=\pi_{\mathcal W}\mathbb E_{\nu_0,g}
                  \exp(\Theta^T\mathsf S^g\Theta/2)
\]

满足 `P₀(0)=1`，奇次数为零，所有偶系数满足 (7)。这使用正的 (4)，不需要 gauge fields 互相独立、posterior concentration 或 E6。相同 Pfaffian 压缩机制已有于 pinned [centered_physical_source_reference.md §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md)；这里不重做其 flat approximation，直接用于任意 real curved center 的实际预算。

以 `e_j(w)` 表示权重的 elementary symmetric sum，定义

\[
A_{\mathcal W}=\sum_{r=1}^{k}b^r e_{2r}(w).
\tag{8}
\]

原 weighted coefficient ℓ¹ norm 给 `∥P₀−1∥_w≤A_𝒲`。没有 pairing factorial。一个 fine site 的完整十二源例子是

\[
A_{\{y\}}=\sum_{r=1}^{6}108^r e_{2r}(\rho_{y,1},\ldots,\rho_{y,12}),
\tag{9}
\]

包括 degree12 saturation。其所有 χ 混合读取由 (6) 的 joint 版本同时覆盖。

## 3. 同一个原分母的局部复 admission

固定有限 coarse bond 集 `\mathcal K`。仅让这些 target links 作有序复左扰动

\[
V_b=E_bV_{0,b},\qquad
E_b=e^{Z_{b,t_b}}\cdots e^{Z_{b,1}},\qquad
z_b=\sum_a\|Z_{b,a}\|,\qquad
\sum_b z_b\le\tau\le1.
\tag{10}
\]

每个 `Z` 是 fundamental `sl₂(ℂ)` generator；反向 links 用 algebraic inverse。原 [October RG/Block.lean 36–72](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36) 的 target dependence 只在 normalized noise 内。令 `Q_b=V₀,b prediction_b⁻¹`，实际 ratio 精确为

\[
\frac{\operatorname{noise}(P,V)}{\operatorname{noise}(P,V_0)}
=D(V;V_0)e^{\ell},
\quad D=\prod_{b\in\mathcal K}\exp[\beta p\operatorname{tr}(E_b-I)/2],
\]
\[
\ell=\sum_{b\in\mathcal K}\frac{\beta p}{2}
       \operatorname{tr}[(E_b-I)(Q_b-I)].
\tag{11}
\]

`D` 是同 numerator/denominator 的非零 deterministic factor。原 tags、likelihood、fine Haar、`f_m` 都未改。`∥Q_b−I∥≤2`、`∥E_b−I∥≤e^{z_b}−1≤2z_b` 给

\[
|\ell|\le q:=4\beta p\tau.
\tag{12}
\]

在本文取

\[
\tau\le\tau_0:=\min\{1,\log(3/2)/(4\beta p)\}.
\tag{13}
\]

令 `a(V)=E_ν₀ e^ℓ`。对整个允许域同时有

\[
|a-1|\le e^q-1\le\tfrac12,\qquad |a|\ge2-e^q\ge\tfrac12.
\tag{14}
\]

所以实际原 body denominator `Z(V)=Z₀D(V;V₀)a(V)` 无零。严格的 open tube 可取 (13) 内部；所有界在任意闭子域一致。实际源多项式恰为

\[
P(V)=\frac{\pi_{\mathcal W}\mathbb E_{\nu_0,g}
          [e^\ell e^{\Theta^T\mathsf S^g\Theta/2}]}{a(V)}.
\tag{15}
\]

它的 body 仍恰为1。compact real fine 积分与有限源多项式的 dominated holomorphy 给共同解析性；`𝕊ᵍ` 和积分坐标在此是 frozen，故没有求导 hard masks，也没有把 complex weights 当 probability。

由 (7)、(14)，对每个非空 `|I|=2r`，

\[
|[\Theta_I]P(V)|\le c(q)b^r,\qquad
c(q)=\frac{e^q}{2-e^q}\le3.
\tag{16}
\]

从而 `∥P(V)−1∥_w≤3A_𝒲`，`∥P(V)∥_w≤1+3A_𝒲`。常数独立于总 lattice volume、窗口位置、real center 的曲率及 eligible period；依赖实际有限窗口权重与 `βp`。若每个 bond 使用相同 per-link radius `r`，须付 `|𝒦|r≤τ₀`，不能偷换成 dense volume-independent polydisc。

稀疏 RN 解析域的基本机制已有于 pinned [actual_orbit_tube_and_history_jets.md §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_orbit_tube_and_history_jets.md)。本次新增的是将其在原 signed bare window 上与**全部 canonical 分量的明确各阶预算**、下面的精确 connected 分块费用及完整窗口重标定连起来；不将 RN 机制单独计作新结果。

## 4. 全次数 connected 预算：只支付真正的偶分块

`log P` 是 body-one even polynomial 的有限 nilpotent log。粗估 `Σ_j(3A_𝒲)^j/j` 会把互相重叠的 source monomials 也计入费用，随窗口放大过于昂贵。用真正不相交分块可得更好的显式预算。

定义正多项式

\[
c_{2r}(c)=\sum_{\substack{\pi\text{ partition of }\{1,\ldots,2r\}\\
                         |B|\text{ positive even for every }B\in\pi}}
                      (|\pi|-1)!c^{|\pi|}.
\tag{17}
\]

开始几项为 `c₂=c`、`c₄=c+3c²`、`c₆=c+15c²+30c³`。对一组 `j` 个互不相交的偶块，外乘块交换的符号为正；在 `log(1+Q)` 的第 `j` 项中有 `j!` 个相同块排列，`1/j` 留下 `(j−1)!`。其内部 shuffle sign 可正可负，绝对值上界由 (17) 给出。因此

\[
|[\Theta_I]\log P(V)|\le b^r c_{2r}(c(q)),\qquad |I|=2r.
\tag{18}
\]

这在 expectation 和 joint Haar 之后应用，包含其生成的 quartic、sextic 和所有更高项。没有把 `log E exp` 换成 `E log exp`。

相应指数母函数为

\[
\sum_{r\ge1}c_{2r}(c)\frac{x^{2r}}{(2r)!}
       =-\log[1-c(\cosh x-1)].
\tag{19}
\]

它只是计数正 majorant，不是物理 bosonic source。故完整原半径 connected 预算为

\[
\boxed{\quad
\|\log P(V)\|_w\le
 B_{\mathcal W}:=\sum_{r=1}^k b^r c_{2r}(3)e_{2r}(w).
\quad}
\tag{20}
\]

所有外代数次数都保留。原半径不需要任何小量条件。若要简单封闭上界，在 `x=1/2` 上，cosh 级数相邻项比从首项之后至多 `1/48`，所以

\[
\cosh(1/2)-1\le6/47<1/6,\quad
-\log[1-3(\cosh(1/2)-1)]\le\log(47/29)<1.
\]

由 (19) 每项非负，

\[
c_{2r}(3)\le(2r)!4^r,\qquad
B_{\mathcal W}\le\sum_{r=1}^k(2r)!(4b)^r e_{2r}(w).
\tag{21}
\]

如果所有 `w_i≤w_*`，右侧≤`k n! max(1,2√b w_*)^n`。对 `n=12(|S|+|T|)`，这是 `exp[O(n log(n+1))]` 的显式有限窗口费用；不含上一证明的 `s^{-12|T|}` 或 `B^{O(|T|)}`，也没有声称随窗口增长一致有界。两套费用对应不同 norm，(20) 不能代替 (1) 的 full support sum。

## 5. 实际完整窗口的局部重标定

同一个中心的参考取

\[
L_0=\log P(V_0),\qquad
L_{\mathrm{cal}}(V)=\log P(V)-L_0.
\tag{22}
\]

这是对既有真实输出的精确加减，原 physical law、source map、`h,ρ` 和 scalar denominator 均不变。`L₀` 含该窗口的全部实际 cumulants；它可由有限数目的原积分定义。本文未计算这些 Haar 积分的数值，也不声称 `L₀` 是只有短距 gauge reads 的 computable local reference。

从 (15) 减去 real-center moment，使用 `|[Θ_I]P₀|≤b^r`，得到

\[
|[\Theta_I](P(V)-P_0)|\le d(q)b^r,
\qquad d(q)=\frac{2(e^q-1)}{2-e^q}\le8q
\quad(0\le q\le\log(3/2)).
\tag{23}
\]

证明是将 numerator 差写为 `E[(e^ℓ−1)(p_I(U,g)−[Θ_I]P₀)]/a`；其中两项分别≤`b^r`。在 (17) 的每个 `j` 块乘积上作 telescoping，保留所有符号后取绝对值，差的费用至多 `j d(q)3^{j−1}b^r`。定义

\[
D_{\mathcal W}=\sum_{r=1}^k b^r c'_{2r}(3)e_{2r}(w),
\tag{24}
\]

其中 prime 是对 `c` 的导数。则

\[
\boxed{\quad\|L_{\mathrm{cal}}(V)\|_w
          \le d(q)D_{\mathcal W}\le32\beta p\tau D_{\mathcal W}.\quad}
\tag{25}
\]

`Σ c'₂r(3)x²r/(2r)!=(cosh x−1)/[1−3(cosh x−1)]` 在 `x=1/2` 上≤`6/29<1`，所以 `D_𝒲` 也服从 (21) 的简单上界。

对任意指定的 `ε_src>0`，若窗口非空且有偶项，取

\[
\boxed{\quad
\tau_{\mathrm{cal}}=
\min\left\{1,\frac{\log(3/2)}{4\beta p},
               \frac{\epsilon_{\mathrm{src}}}{32\beta pD_{\mathcal W}}\right\}>0.
\quad}
\tag{26}
\]

便在**实际**复 tube 上同时得到 `Z(V)≠0` 和 `∥L_cal(V)∥_w≤ε_src`。若 `D_𝒲=0`，源余项恒为零，删去最后一项。无需先假设 (1)、`R≥A²` 或 E6 scalar gas。代价是 tube 随完整窗口费用缩小，并使用真实中心的全部有限 cumulants。这是明确的局部重标定方案及其实际 admission 范围。

## 6. 一类确切非平坦、可置于 all-good 阈值内的中心

取远离 AP seam 的一个 coarse site `x`，在 sufficiently large eligible torus 上令除了两条 outgoing spatial links 之外所有 target links为单位阵：

\[
V_{0,(x,1)}=c+s\mathbf i,\qquad
V_{0,(x,2)}=c+s\mathbf j,\qquad
c=\frac{1-r^2}{1+r^2},\quad s=\frac{2r}{1+r^2},\quad
0<r\le\min\{1/16,t_H/8\}.
\tag{27}
\]

`𝒦` 可以取这两条 links，或包含它们和源窗口邻域的任何预先指定有限集。源窗口可含 `x` 对应 coarse retained site 与该 cell 中任意有限 fine sites 的全部12分量。

在 `x` 的正 plaquettes：

\[
P_{13}=c+s\mathbf i,\quad P_{23}=c+s\mathbf j,\quad
P_{12}=(c+s\mathbf i)(c-s\mathbf j).
\]

最后一个的 vector part 是 `(cs,−cs,−s²)`，`P₂₃` 的 vector part 是 `(0,s,0)`；其 cross 为 `(s³,0,cs²)`，长度恰为 `s²>0`。因此在 `x` 形成真正非平坦、非退化的双 plaquette 曲基。它只在有限 patch 改变 field，不是 flat holonomy。

四维共有11个 positive plaquettes 受影响：10个 scalar part 为 `c`，一个为 `c²`。每个 normalized trace-price ≤`4r²`，总和 `10(1−c)+(1−c²)≤24r²`。每个 fundamental chord 至多 `√2 s≤2√2 r<t_H/2`，所以该实中心可处于原 Healthy 阈值内。未受影响处恰平坦；双-plaquette frame 只在所需 patch 非退化，未假装全 lattice 都有同一曲 frame。

(3)–(26) 对 (27) 实际成立，因为它们只使用原 bare positivity 和 compactness。并不需要由 all-good 标签推出 E6 admission。对该中心取 (26)，即得到一类具体、非平坦 local backgrounds 的完整有限窗口实际源预算。原 compact gauge transforms 的整条 orbit 亦由原 change-of-variables covariance 得到；任意 unequal component radii 的坐标旋转费用须照实计算，本文的逐坐标预算在每个原坐标系中直接成立，不靠改变原权获得。

## 7. 全阶 ordered gauge / Grassmann jets

在 (13) 或 (26) 的 half tube 内，取事先给定、支撑于 `𝒦` 的 ordered link profiles `X₁,…,X_j`，设

\[
a_i=\sum_{b\in\mathcal K}\|X_i(b)\|.
\]

用实际顺序定义

\[
\mathscr J_{\boldsymbol X}F(V)=
\left.\partial_{z_1}\cdots\partial_{z_j}
F(e^{z_jX_j}\cdots e^{z_1X_1}V)\right|_{z=0}.
\tag{28}
\]

若某 `a_i=0`，对应 derivative 为零。否则各 Cauchy radius 可取 `r_i=τ/(2j a_i)`；所有 increments 的总 length≤`τ/2`，与当前 half tube 合计仍在 outer tube。每参数仅微分一次，故

\[
\|\mathscr J_{\boldsymbol X}\log P\|_w
 \le(2j/\tau)^j\Big(\prod_i a_i\Big)B_{\mathcal W}.
\tag{29}
\]

对 (26) 的 calibrated log，最后的 `B_𝒲` 可换为 `ε_src`。顺序未对称化，相同 link 和重复方向均允许；若采用原 divided gauge convention，再除以 `j!`。`j=0` 因子定义为1。

对原 ordered left Grassmann derivative `∂_I=∂_{i_t}⋯∂_{i_1}`，weighted coefficient norm 满足

\[
\|\partial_I F\|_w\le\Big(\prod_{a=1}^t w_{i_a}^{-1}\Big)\|F\|_w.
\tag{30}
\]

重复 Grassmann index 则为零。将 (30) 乘入 (29) 即得完整混合 jets，含 coincident/contact/saturation 读取；所有待微分 slots 先纳入窗口，不能先删去再微分。源 anchor、AP signs 与原读取位置始终保留。

若 profiles 以 anchor `o` 计 `∥X_i(b)∥≤t_i(1+d(b.1,o))^q`，则付实际
`a_i≤t_i Σ_{b∈𝒦}(1+d(b.1,o))^q`。这里只是有限-K 费用，没有从 endpoint 界推导 remote read decay。

## 8. 为什么这还不能验收旧 full support 预算

先说明不截断 χ 时，有限 canonical 源究竟可以支付什么。设 `\mathcal I_T` 是 T 上全部 fine slots，令

\[
I_T(U,g)=\exp\left(\tfrac12\eta_T^TT_T^g\eta_T+\eta_T^TH_T^g\chi\right),
\qquad\lambda_i(U,g)=\sum_a|H^g_{ia}|h_a.
\]

完整 fixed-field exponential 精确分解为 `e^{Eχ(U)}I_T(U,g)`，χ 完全不截断。将一个 η 子集分成内部 `ηη` contact 的偶子集和剩余 mixed 行，用 `∥Tᵍ∥≤u` 的 Pfaffian bound，得到

\[
\begin{aligned}
\|I_T\|_{h,\rho}
&\le\sum_{\substack{A\subset\mathcal I_T\\|A|\ \mathrm{even}}}
  u^{|A|/2}\rho_A\prod_{i\in\mathcal I_T\setminus A}(1+\rho_i\lambda_i)\\
&\le\prod_{i\in\mathcal I_T}[1+\rho_i(\sqrt u+\lambda_i)].
\end{aligned}
\tag{30a}
\]

混合 χ 行的外乘反对称性只产生符号；没有多余 factorial。[原 W5 (28)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md#L468) 给实际 volume-independent row 费用。令 `α=log(1+γ/16)`，可安全取

\[
\lambda_i\le\lambda_*=
\sqrt3\,\frac{24\sqrt L\,h_{\max}}{\gamma}
\left(\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right)^4,
\quad\mathcal R_T=\prod_{i\in\mathcal I_T}
               [1+\rho_i(\sqrt u+\lambda_*)].
\tag{30b}
\]

`√3` 付实际 fine Haar 旋转的一行 ℓ¹ 费用；这仅是原 preconditional source leg 的行估计。对同一个实际 normalized law，保留所有 χ 的 moment 满足

\[
\begin{aligned}
\|P_{\mathrm{all}\chi,T}(V)\|_{h,\rho}
&\le c(q)\mathcal R_T\,
                 \mathbb E_{\nu_0}\|e^{E_\chi(U)}\|_h\\
&\le c(q)\mathcal R_T
       \sum_{r\ge0}[L(1+u)]^r e_{2r}(h).
\end{aligned}
\tag{30c}
\]

这给完整有限源插入的实际原半径费用 `𝓡_T=exp[O(|T|)]`（原权固定有界时），没有截去任何 χ 次数。右边 retained majorant 随总体积增长；同一随机 `e^{Eχ(U)}` 仍在 posterior 平均内部，不能除掉它或把平均拆成两个平均。尤其 (30c) 没有证明 `∥P_allχ,T∥≤𝓡_T∥P_allχ,∅∥`，没有从 moment 的绝对界得到 full connected rooted norm。它明确定位了局部重报价能解决的源插入费用与仍需解决的 retained connected 费用。

上一份 (1) 的 `X` 含全部 gauge determining reads、primitive/guard/seed/Haar/site/source 读取，且对所有含 root 的 `X` 绝对求和。本文的 `𝒦` 是**允许变化的 target links**。即使固定 `𝒦` 外 links，(15) 的系数仍通过整个真实 posterior 依赖它们。把 `𝒦` 误称为 `LocalOn` support 是错误的。

November donor [Runnel/Token.lean `Crop`, lines31–35](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31) 分别要求 common complex bound、真正 `LocalOn` 和逐 label gauge law；`Crop.joined` 的 proof 使用 union agreement 与 intermediate gauge cancellation，`Pack/Heritage`, lines69–78 另要求 rows/columns。本文满足有限窗口共同解析预算及原整体 covariance，未构造其完整 labelled `Pack`。

本证明在每个有限体积可令 `S` 等于全部 coarse sites，精确保留全部 retained 次数；然而 `n` 随总体积增加，(20)、(24)、(26) 不再 volume-uniform。有限窗口也不足以单独控制所有 remote partners 的 rooted summation。标量 normalized law 的 TV 上界没有空间衰减，不能靠它补出 full retained connected support。本文没有用修改物理 `h,ρ` 来藏掉这种损失。

在已合法的 E6 chart 内，独立供应链审查给出有用的重新报价：固定 `R=A²`，保留 `eA²(D_N+D_F)≤θ` 和 `A²t_f≤1`；完整 canonical source 可按固定 open-word grouping 给 `R₁+R₂=O(B⁴)`、`s^{-1}=O(B⁸)`；实际 cold fee为 `O(B⁹ log B)`，可用 `Buy.quoted` 的固定 bill polynomial支付。五类 optional 及 packet 同时报价后可取两个 tree ratios `q₁≤3/16`、`q₂<1/16`。全部原 retained 次数和 joint H-before-log 保留。详见本包独立 [admission_source_audit.md](admission_source_audit.md)。

但原 [E6 `Target.issue`, lines94–106](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean#L94) 的顺序是先选 cutoff `n`，然后只对 `L≥n` 提供实际 acquisition。它合并 `Grant.order`、`Coat.scopes`、`recommends` 三个 cutoff。具体 [Peak.lean `Goals.fine`, lines63–86](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Peak.lean#L63) 含

\[
\frac2{\sqrt d}\left(\frac{A_{\max}}{L^2}+\tau_*\right)<\frac14,
\quad \tau_*=\sqrt d/32.
\tag{31}
\]

其具体 proof 选整数 `n>32A_max/√d`。令返回值≤3至少需要 `A_max<3√d/32`；较弱的 (31) 本身在 L3 要求 `A_max<27√d/32`。现有来源没有这份 L3 比较。推迟 `β` 或缩小 source proof 参数不改变这些 pre-L 常数。这是未实例化的量词条件，不是证明 L3 不可能。

因此 full supported admission 的下一步是同一 elementary L3 上的 actual `GrantBodies/Cash` 入口，或能直接控制原 posterior 的 full read connected expansion。改用更大 direct odd L 会改变原 fermion schedule，本文不这样补洞。

## 9. 验证、独立审稿与未完成事项

实际执行 `python -I -B outputs/verify_local_source_budget.py`，脚本作者、主会话和独立数学 reviewer 的运行均 exit 0；主会话另重跑了补齐 `c'` 检查后的最终版本，全部通过。见 [精确脚本](verify_local_source_budget.py) 和 [运行记录](local_source_budget_verification.txt)。覆盖完整12η六对窗口与4η+4χ dense mixed 窗口的全 exponent/log、同一 changed denominator、Pfaffian coefficients、非零 saturation、contact 与负控；偶分块递推分别对照 `c₂r` 与 `c'₂r` 的独立 formal EGF（r=1…6，c=1,2,3），核对逐系数重标定；直接枚举非平坦 patch 的11块 positive plaquettes；检查旧 grade absorption 和 cold polynomial inequality。rational mixtures 只验证有限代数，positive real reweight 不作为 complex RN 分母论证的程序验证。后者以及 arbitrary-order EGF bound 是正文解析证明；没有评价 physical Haar posterior 或证明空间 mixing。

[local_budget_math_review.md](local_budget_math_review.md) 是独立数学审查，核对原 W2/W5/noise 符号与正性、式(17)–(26)、(30a)–(30c)、完整 ordered jets 和范围，并独立执行66项整数/有理计算，其中偶分块检查覆盖 degree2至64。[admission_source_audit.md](admission_source_audit.md) 是另一独立上下文的 source/gate 与最终范围审查，逐条追溯原 E6 proof 的量词和共同报价。两份均通过本文明确范围的内部 AI 审查；不代替外部人类 refereeing 或完整形式化验证。

本机 PATH 未发现 `lean` 或 `lake`。本包没有新 Lean 编译声明，没有把上游旧 Lean records 算为本次执行。

仍未完成：原 elementary L3 的完整 E6 acquisition；对全 retained、所有 remote supports 统一的原半径 common catalogue；一般 nonlinear gauge-dependent current dictionary 的真实 insertion/read 费用；rough covered normalized log；incoming nonzero W 的后续 actual chart；critical trajectory、changing calendar、all-depth 和 continuum/volume limits。本包解决的是原 law 上非平坦中心的完整有限窗口预算及局部重标定，不关闭 Issue #138 或 C15。
