# 固定有限程 scalar reference 的实际 Ward 障碍

最后核对：2026-12-02（Asia/Shanghai）。

Issue #138 / `cliff40-04` / Wilson–Majorana C15 / PR #274。
指定输入：`d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a`。
人类操作方沿用 live Issue 的 Renko6626；本地研究与整合：OpenAI Codex；
有限图/Fisher 推导及另行数学、来源审查：分别运行的 `gpt-6.1-sol` 子任务。
这些是内部 AI 贡献与审查，不是外部人类审稿或 Lean 证明。
拟供既有目录 `n1/research/cliff40_20261126/04/renko_november_generated_admission/`
独立审查；本次仅交付本地文件，没有提交、推送或修改共享协调记录。

## 结论及量词

**对每一个预先固定的有限作用程，都存在一个依赖该作用程的正 penalty 上限，
使任何该作用程的 scalar reference 都不能把实际单键 score residual 降到有界。**
这包括含 rectangle、任意更多有界 loops、任意非线性 loop 函数的参考；不限制其
实系数的大小、符号或随强度/体积的变化。关键限制是该键的 reference score
确实只读取一个固定有限的 coarse-link 集合。

这是原 **bare direct odd-L step、m=W=0** 的结论。固定 L、patch J 和正 penalty p，
保留全部原标签、原正中间 Pfaffian body、thermal seam、所有原 gauge-noise bonds。
在 `all_active_incident_score_20261201.md` 的 sharp-energy 晚期合法子序列上，
对任何 H-local reference score fβ，证明

\[
\liminf_{\beta\to\infty}
 \frac{\mathbb E_q(S_b-f_\beta)^2}{\beta p}
 \ge \frac{c_F^2}{c_F+pD_F}-c_H
 \ge \delta-pD_F.                                      \tag{T}
\]

这里 H 是包含该读取集合的固定格盒，F 是在盒外加一条路径得到的固定有限图；
\(c_G=1-R_{\rm eff}^G(u,v)\)，\(b=(u,v)\)，\(\delta=c_F-c_H>0\)，
\(D_F>0\) 由原 predictor 的有限个实际回路矩及一个有限有理矩阵明确给出。
特别地，\(0<p\le\delta/(2D_F)\) 时 liminf 至少为 \(\delta/2\)，
故足够晚的选定强度有残差平方至少 \(\delta\beta p/4\)。

量词为 **∀固定 H，∃p₀(H)>0，∀固定 p∈(0,p₀(H)]**。
没有证明某个统一 p₀ 对全部作用程有效，也没有证明任意给定 p 下所有有限程均失败。
H 不得随 β 扩大。选出的强度不是任意预先指定的离散 calendar。
原 KernelChoices 允许 p>0；完整 November admission 是否允许此小 p 区间仍需另证。
本结论不依赖上一份六面/十边矩形候选定理的正确性。

下面给出完整手证。电网络只计算有限图的几何常数；所有 Fisher、Ward、回路矩
都取自真实原始测度，不使用 Gaussian 或独立 plaquette 替代物。

## 1. 原测度、源及单位

设 probability Haar 为 dU、dV，完整有限标签为 k，原 likelihood 为 ℓ(U,k)，
\(\sum_k\ell(U,k)=1\)。定义

\[
 H_W(U)=\sum_{\text{positive fine faces }a}(1-\tfrac12\operatorname{tr}U_a),
 \quad M(U)=D_W(0;U)+Q(U)^TQ(U),
 \quad f(U)=L^{-6N_c}\frac{\operatorname{Pf}(C_fM(U))}{\operatorname{Pf}(C_f)},
\]
\[
 Z_\beta=\sum_k\int e^{-\beta H_W(U)}f(U)\ell(U,k)dU,
 \qquad d\pi_\beta=Z_\beta^{-1}e^{-\beta H_W}f\ell\,dU,dk.       \tag{1}
\]

`odd_ratio_and_complex_tube.md` (10)–(13) gives
\(\gamma=2/[L^3(L^2-1)]\), \(s_{\min}(M)\ge\gamma\), \(\|M\|<10\),
and the positive **oriented** Pf ratio f>0 on every real compact fine field.
This is the direct odd-L block, not a replacement by composed ratio-three contacts.
H_W is the sum of prices: the older physical Ward note's action is
\(S_W^{\rm physical}=4H_W\), with \(\beta=4/g^2\).

For the actual tagged predictor P_e(U,k), set

\[
 h(g)=\tfrac12\operatorname{tr}g,\quad Z_t=\int e^{th(w)}dw,
 \quad c_t(w)=Z_t^{-1}e^{th(w)},\quad t=\beta p,
\]
\[
 K(U,k,V)=\prod_{e\in E_{\rm torus}}c_t(V_eP_e^{-1}),
 \quad q(V)=\int K\,d\pi_\beta,
 \quad d\nu_V=K\,d\pi_\beta/q(V).                         \tag{2}
\]

Every normalizer and every original bond is present. Equivalently, sample the
original U,k and then independent central dice W_e with density c_t, setting
V_e=W_eP_e. Only this conditional forward sampling is independent. The latent
predictors, posterior, and target links generally are correlated.

For a finite link graph G, integrating all outside target links gives exactly

\[
 q_G(V_G)=\int\prod_{e\in E(G)}c_t(V_eP_e^{-1})d\pi_\beta.        \tag{3}
\]

The prior is still the original **full-volume** prior (1). No fine link or tag has
been removed. All q_G are strictly positive smooth probability densities on
their compact product groups. Their values and all finite target derivatives
are legitimate finite compact integrals even when predictor branches are hard.

Use a unit quaternion generator A with A²=−I and metric −tr(AB)/2. For
\(b:u\to v\), X_b means V_b→exp(sA)V_b. Put
\(S_{G,b}=X_b\log q_G\), \(I_{G,b}=\mathbb E_qS_{G,b}^2\); S_b denotes the
full-torus score. The physical Ward note's generators −iσ_a/2 have half this
length; no constants below use that different normalization.

The complete physical source identity remains, before gauge integration,

\[
 f(U)\exp\left[-\tfrac12\chi^TC_cD_{\rm phys}\chi
 +\sqrt L\,\eta^TFM^{-1}Q^T\chi
 -\tfrac12\eta^TFM^{-1}C_f^{-1}F^T\eta\right]
 \left\langle e^{-W(U,\lambda'+\sqrt L M^{-1}Q^T\chi
                   -M^{-1}C_f^{-1}F^T\eta;\eta,J_{\rm src})}\right\rangle_M,
                                                               \tag{4}
\]
where \(D_{\rm phys}=L(I-QM^{-1}Q^T)\). The theorem uses the specified bare W=0
and empty-source scalar body, but does not delete any term of (4) from the
theory. Arbitrary physical polynomial insertions keep their actual numerator
\(Z_\beta q(V)\mathbb E_{\nu_V}R\). Extracting a scalar r is only the identity
\(Z_\beta r(V)[q(V)/r(V)]\mathbb E_{\nu_V}R\).
Terminal Berezin integration and the original signed physical denominator are
unchanged. The reduced latent gauge flows used below prove scalar identities;
they do not supply transport estimates for arbitrary source insertions.

## 2. Actual finite-loop bounds on the selected strengths

Here the only imported quantitative physical input is the original all-tag
predictor comparison plus the bare sharp-energy argument. We give the constants
and reasoning so that this input can be checked independently.

Let
\[
 a_L=48+6\log(10/\gamma)+4\log24,
 \qquad K_0=24+2a_L/\log2.                                \tag{5}
\]
The Pf ratio bounds and the product Haar ball of chord β^(−1/2) give, for
\(\mu=f,dU/\int f,dU\),
\[
 -\log\mathbb E_\mu e^{-sH_W}\le N_f(a_L+6\log s),\qquad s\ge1.
\]
Indeed each fine plaquette costs at most 8/s, there are 6N_f faces and 4N_f
positive links, each ball has mass at least s^(−3/2)/24, and the global f ratio
is at most (10/γ)^(6N_f). Holding the period, m=0 and body f fixed on [R,R²],
R≥2, integration of −∂s log Eμ exp(−sH_W) yields
\[
 \frac1{\log R}\int_R^{R^2}\frac{s\,\mathbb E_{\pi_s}H_W}{N_f}\frac{ds}{s}
 \le12+a_L/\log R.
\]
At least half its logarithmic measure therefore satisfies
\[
 \mathbb E_{\pi_\beta}H_W/N_f\le K_0/\beta.                \tag{6}
\]
Coarse-cell translations preserve this bare law, including AP spin signs by
matched signed permutations and the tag sum by its original permutation.
Thus every specified fine face costs at most L⁴K₀/β in expectation on (6).
No symmetry exchanging the thermal and spatial axes is used.

For a fixed contractible coarse closed walk C of length m_C, choose a finite
plaquette word filling with a_C coarse plaquettes, counting multiplicities.
The actual all-tag bond comparator and fine filling imply
\[
 d(P_C,I)\le (m_CC_{\rm wire}+a_CL^2)
       \max_{a\in\mathcal D_C}d(U_a,I),
\]
\[
 C_{\rm wire}=32R_*(8R_*+1)^2(\max(2,\mathrm{alignCost}({\rm Patch}))+1),
 \qquad R_*=(J+4)L.                                      \tag{7}
\]
The finite template \(\mathcal D_C\) includes every original predictor comparison
rectangle and the entire fine filling. Let M_C be its cardinality before
periodic projection, with orientation/multiplicity enlarged when needed. Since
d²=2 price, (6) gives
\[
 \mathbb E_{\pi_\beta}\mathrm{price}(P_C)\le B_C/\beta,
 \qquad B_C=(m_CC_{\rm wire}+a_CL^2)^2 M_C L^4K_0.          \tag{8}
\]
Closed walks with backtracking are allowed; cancelling adjacent inverses and
commuting coordinate steps gives a finite such filling in Z⁴. All constants
are computable from fixed finite paths. This includes every fundamental loop
used below. Periods must embed the complete graph and its comparator/filling
templates without unintended link identifications and meet the inherited
predictor margin. Increasing a legal even period supplies this condition.

For a graph G with rooted tree T_G, let its fundamental based walks be C_i and
define
\[
 K_G=2\sum_{i\in E(G)\setminus T_G}B_{C_i}.               \tag{9}
\]
Then the tree-gauge chord holonomies Z_i obey
\[
 \mathbb E_{\pi_\beta}\sum_i d(Z_i,I)^2\le K_G/\beta.     \tag{10}
\]
These are actual full-prior loop moments. They require neither fine-field
fourth moments, a central limit theorem, a pointwise small-field restriction,
nor posterior independence.

If numerical template enumeration is undesirable, an explicit conservative
choice for a length-m rooted walk is a_C=m² and
M_C=6(2R_*+2mL+3)⁴. To see this, sort its signed coordinate steps by axis:
at most m² interchanges, each paid by one conjugated coarse plaquette, leave
only cancelling same-axis steps because the lift is closed. Every intermediate
vertex remains in the coordinate box of radius m. Its fine filling and all
bond-comparison rectangles fit in the enlarged box of radius mL+R_*+1.
This supplies a finite stage-and-path-only upper bound in (8), without an
unspecified geometric existence constant.

## 3. Nested information and finite graph geometry

For H⊂F and b∈H, differentiation of (3) gives the exact conditional projection
\[
 S_{H,b}=\mathbb E_q[S_{F,b}\mid V_H]
         =\mathbb E_q[S_b\mid V_H].                       \tag{11}
\]
Consequently, for any real square-integrable H-measurable fβ,
\[
 \mathbb E_q(S_b-f_\beta)^2
 =I_{\rm torus,b}-I_{H,b}+\mathbb E_q(S_{H,b}-f_\beta)^2
 \ge I_{F,b}-I_{H,b}.                                   \tag{12}
\]
If fβ is not square integrable its residual is infinite, since |S_b|≤t.
This already permits arbitrary β-dependent nonlinear local functions.
Complex local scores satisfy the same lower bound with absolute squares,
by applying (12) to their real part and retaining the nonnegative imaginary part.

Give every graph edge unit conductance. Let B be the vertex-edge incidence
matrix with column e equal to δ_tail−δ_head. The cycle space is ker B; write Π_G
for its Euclidean orthogonal projection. Then
\[
 c_G=(\Pi_G)_{bb}=1-R_{\rm eff}^G(u,v).                   \tag{13}
\]
To verify (13), the orthogonal complement is the gradient space. The squared
norm of the gradient projection of e_b is
d_bᵀL_G^+d_b=R_eff, where L_G=BBᵀ and d_b=δ_u−δ_v. Equivalently the minimizer
of Σ_e[1_(e=b)−(λ_x−λ_y)]² solves L_Gλ=d_b. Ground λ_u=0. The maximum
principle puts every λ_x in [−R_eff,0]⊂[−1,0], since the direct unit edge b is
present. The minimum energy is c_G. These are identities of finite real matrices.

## 4. Exact non-Abelian upper bound for a local marginal

Choose a spanning tree T_H containing b, root u. Every predictor configuration
on H has unique coordinates
\[
 P_{xy}=g_xZ_eg_y^{-1},\qquad g_u=I,\quad Z_e=I\ (e\in T_H).       \tag{14}
\]
Here Z_e for a chord is the holonomy of the fundamental walk based at u. The
actual pushforward of πβ to P_H is gauge invariant: the prior and same-tag
likelihood are invariant, and every predictor transforms at its endpoints.
The fixed-root gauge subgroup acts freely on (14) by independent left
translations g_x→k_xg_x, leaving Z fixed. Uniqueness of invariant probability
on the product compact group gives the exact disintegration
\[
 d\mu_H(P)=\prod_{x\ne u}dg_x\,d\zeta_H(Z).               \tag{15}
\]
The chord measure ζ_H may be singular. No density or smoothness of predictors
is needed, and no right-flow change in the original hard branches is asserted.

For fixed real λ with λ_u=0, the right flows g_x→g_x exp(sλ_xA) preserve (15).
They differentiate predictors by \(\dot P_e=B_eP_e\), with
\[
 B_e=\operatorname{Ad}(g_x)
       [\lambda_xA-\lambda_y\operatorname{Ad}(Z_e)A].      \tag{16}
\]
For a target left direction B, write s_e(B)=t h(B V_eP_e⁻¹). Direct
differentiation of the inverse predictor gives −s_e(B_e). Integrating this
derivative of the exact kernel against (15) therefore proves
\(\mathbb E_{\nu_{H,V}}\sum_es_e(B_e)=0\). Together with
S_H,b=Eν s_b(A), this gives
\[
 S_{H,b}=\mathbb E_{\nu_{H,V}}
        \sum_es_e(\mathbf1_{e=b}A-B_e).                  \tag{17}
\]

Let κ_t=E_c_t h(W). The central dice have mean-zero imaginary parts and
\[
 \mathbb E s_e(B)s_e(D)=t\kappa_t\langle B,D\rangle,
 \qquad 0\le\kappa_t\le1.                               \tag{18}
\]
For example, if W=w₀+Σ_a w_aA_a, integration by parts of X_a w_a=w₀ gives
t E w_a²=E w₀, while centrality kills cross terms. Conditional on the latent
predictors, different dice are independent and all B_e are fixed. Jensen in
(17), followed by the **original forward** average, proves exactly
\[
 I_{H,b}\le t\kappa_t\mathbb E_{\pi_\beta}
                   \sum_e\|\mathbf1_{e=b}A-B_e\|^2.      \tag{19}
\]

Choose λ to be the electrical minimizer of §3. Because b is a root tree edge,
B_b=−λ_vA; hence its residual is (1+λ_v)A. Every other tree edge has squared
norm (λ_x−λ_y)². For a chord, the exact identity is
\[
 \|\lambda_xA-\lambda_y\operatorname{Ad}(Z_e)A\|^2
 =(\lambda_x-\lambda_y)^2+
   \lambda_x\lambda_y\|A-\operatorname{Ad}(Z_e)A\|^2.      \tag{20}
\]
Since |λ_x|≤1 and
\(\|A-\operatorname{Ad}(Z)A\|^2\le4(1-h(Z)^2)\le4d(Z,I)^2\),
(10), (19) and (20) imply
\[
 \boxed{I_{H,b}\le t\kappa_t c_H+4p\kappa_t K_H
                  \le t c_H+4pK_H.}                     \tag{21}
\]
In particular limsup I_H,b/t≤c_H. The error is additive O_H(p); it is not O(tp).
This is the new upper estimate needed to rule out all local functions, rather
than only a prescribed finite-dimensional force span.

## 5. Actual finite-loop Ward lower bound on a larger graph

Use a rooted tree T_F containing b. Orient each chord e_i=(x_i,y_i) and let
Q_i(V) be the **target** loop along the tree from u to x_i, through e_i, then
back along the tree from y_i to u. Its signed incidence row is C_i. The matrix
C has independent rows, since the chord columns form the identity. Set
\[
 G=CC^T,\quad d=Ce_b,\quad a=G^{-1}d,\quad
 c_F=d^TG^{-1}d=\|C^Ta\|^2,\quad D_F=K_F\|a\|^2.         \tag{22}
\]
The first c_F agrees with (13), because the rows span the cycle space. All
matrix entries and a are rational and exactly computable. For the graphs in
§6, c_F>0 and a≠0.

Let y_i(V)=Im_A Q_i(V) and Y=Σ_i a_i y_i. Since b is a root-adjacent tree edge,
each fundamental word contains it only as the first edge, the last inverse,
both in a conjugating pair, or not at all. Thus the following derivative is
**exact at arbitrary targets**, including the conjugating-pair case:
\[
 X_b y_i=C_{ib}h(Q_i),\qquad
 \mathbb E_q(Y S_{F,b})=-\mathbb E_q X_bY.                \tag{23}
\]
The second equality is Haar integration by parts in the actual marginal (3).
The predictor holonomy Z_i, unlike Q_i(V), is independent of the target and is
not the differentiated observable.

We now estimate the exact moments in (23). For one original die,
\[
 \mathbb E d(W,I)^2\le3/t,\qquad
 \mathbb E d(W,I)^4\le15/t^2,\qquad \kappa_t\to1.          \tag{24}
\]
Indeed r=1−h(W) has density proportional to
r^(1/2)e^(−tr)√((2−r)_+) on r≥0. The last factor is decreasing; symmetrizing
covariance with an independent copy shows each increasing r^k has expectation
at most its Gamma(3/2,t) expectation. Therefore Er≤3/(2t), Er²≤15/(4t²),
and d²=2r. This proves (24) without an asymptotic substitute for c_t.

Apply the latent tree gauge (14) to the target links. The based loops are
unchanged, the root and the b-direction A stay fixed, and
\[
 V'_e=W'_eZ_e,\qquad W'_e=g_x^{-1}W_eg_x.                 \tag{25}
\]
The W'_e are still independent central dice and independent of Z. At Z=I the
linear noise coefficient of y_i on edge e is C_ie A. Write η_e=Im W'_e and
expand only the finitely many dice factors:
\[
 Y(W'Z)=Y(Z)+\sum_e L_e(Z)\cdot\eta_e+\mathcal R(W',Z).  \tag{26}
\]
Every L_e is a fixed polynomial in the compact Z and
\(L_e(I)=(C^Ta)_eA\). The scalar part W₀−1=−d(W,I)²/2 is included in the
remainder. Product expansion, with each intervening Z of norm one, gives
\[
 |\mathcal R|\le C_{F,a}\sum_{e\in F}d(W'_e,I)^2,
 \qquad \mathbb E\mathcal R^2\le C'_{F,a}/t^2.             \tag{27}
\]
For clarity, the first bound follows by telescoping a word of length m twice:
after subtracting its linear (W−I) terms, all remaining terms contain two
increments, with norm at most a sum of pairwise increment products. Replacing
W−I by ±η adds only the scalar d²/2 terms. Cauchy bounds the resulting finite
sum by a constant times Σ_e d_e², also for repeated occurrences of a link.
An upper constant may be taken from the lengths and |a_i| alone; multiplying
(24) by the number of edges squared proves the second bound.

By (10), Z→I in mean square uniformly in the legal volumes. Polynomial
Lipschitz bounds on the fixed compact product give
\[
 \mathbb E\sum_e\|L_e(Z)\|^2=c_F+o(1).                   \tag{28}
\]
At the predictor tree gauge, Q_i(P)=Z_i exactly. Hence
\[
 t\mathbb E Y(Z)^2
 \le t\|a\|^2\mathbb E\sum_i|\operatorname{Im}_A Z_i|^2
 \le pK_F\|a\|^2=pD_F.                                 \tag{29}
\]
Conditional on Z the linear term in (26) has zero mean, so its cross term with
Y(Z) vanishes exactly. Using (18), its second moment multiplied by t tends to
c_F. The other cross terms multiplied by t are respectively O(β^(−1/2)) and
O(t^(−1/2)), by (27), (29) and Cauchy; the squared remainder contributes O(1/t).
We have proved the actual moment estimate
\[
 t\mathbb E_qY^2\le c_F+pD_F+o(1).                      \tag{30}
\]
The same finite telescoping, (10) and (24) imply Q_i(V)→I in mean square.
Consequently (23) gives
\(\mathbb E_qX_bY=\sum_i a_i C_{ib}+o(1)=c_F+o(1)\).
Cauchy–Schwarz in (23) now yields
\[
 \boxed{\liminf I_{F,b}/t\ge c_F^2/(c_F+pD_F).}           \tag{31}
\]
This is a finite loop-moment hierarchy for the actual law. No latent/noise
mixed term, scalar part of a die, repeated edge, or normalization is omitted.

## 6. A strict geometric gap for every fixed local range

Enlarge any proposed finite determining set of the reference score to the
induced lattice box H with vertices
\[
 x_1\in[-R,R+1],\qquad x_2,x_3,x_4\in[-R,R],\qquad R\ge1,
\]
and b from u=(0,0,0,0) to v=(1,0,0,0). All ordinary nearest-neighbor edges
between these vertices are included. It is legitimate to enlarge a local
read: an H₀-measurable function is also H-measurable.

Solve L_Hφ=δ_u−δ_v and center its additive constant so that reflection
x₁→1−x₁ sends φ to −φ. On the connected left half x₁≤0 the reflected boundary
edge contributes 2φ at x₁=0. The other terms are the usual nearest-neighbor
differences, and the source at u is +1. The minimum principle implies φ≥0
there; a zero would propagate through this connected half to u and contradict
its equation. Thus φ>0 throughout the left half and φ<0 in the right half.

Take A₀=(−R,R,0,0), B₀=(R+1,R,0,0). Add the path going first to x₂=R+1,
then straight in the x₁ direction, then back down to B₀. Its ℓ=2R+3 edges
and internal vertices lie outside H. Call the union F. Eliminating the
internal degree-two vertices is a resistor of resistance ℓ between A₀,B₀.
The finite rank-one inverse identity gives
\[
 \delta=c_F-c_H=R_{\rm eff}^H(u,v)-R_{\rm eff}^F(u,v)
 =\frac{[\phi(A_0)-\phi(B_0)]^2}
        {\ell+R_{\rm eff}^H(A_0,B_0)}>0.                 \tag{32}
\]
One can verify the identity without an inverse convention: if L_Hψ=δ_A₀−δ_B₀,
then the new unit-current potential is φ−αψ, with
α=[φ(A₀)−φ(B₀)]/[ℓ+ψ(A₀)−ψ(B₀)]. Its u−v voltage drop changes by
α[φ(A₀)−φ(B₀)], using symmetry of L_H. This is (32).

Combining (12), (21), and (31) proves (T). For x≥0,
c_F²/(c_F+x)≥c_F−x, so the stated p₀=δ/(2D_F) suffices. The explicit
B_C in (8) are strictly positive, making D_F>0. If a separate input gave
K_F=0, the same argument would instead allow every p>0.

The bounds used to make all o(1) terms small depend only on the fixed graph,
L,J,p and comparator templates. Thus the late threshold is uniform in legal
volumes along the selected good strengths. One may choose the fixed period
on each interval [R₀,R₀²] large enough for its full calendar margin and these
templates, then select good β by (6). This is the same subsequence quantifier
as the supplied incident-score note, not every discrete calendar.

For a local scalar action log r=Σ_X A_X(V_X), all terms whose support contains
b contribute to X_b log r; require their **entire** union of determining reads
to lie in a fixed H. Smooth loop functions and finite-range sums satisfy this
when their defining range is fixed. Coefficients may depend on β, volume and
external fixed parameters. Target-dependent coefficients are also covered
if their derivatives and full reads stay in H; their extra derivative terms
must be included in fβ. No integrability or bounded-coefficient escape exists,
since (12) already treats every H-measurable function.

## 7. Exact local matching and the larger-loop detector

There is no contradiction with fitting all previously tested Ward moments.
The actual marginal reference
\[
 r_H(V)=q_H(V_H)
\]
is a globally defined normalized positive density (uniform outside H), with
X_b log r_H=S_H,b. For every smooth φ(V_H),
\[
 \mathbb E_q[\phi(S_b-X_b\log r_H)]=0.                   \tag{33}
\]
Thus it matches every H-supported Ward test, not only plaquettes. For the
graph consisting of all six b-incident faces plus the earlier 3×2 ten-edge
rectangle with b the middle lower-side edge, there are 28 edges, 22 vertices
and seven independent cycles. A tree gauge reduces its invariant scalar
reference to seven based holonomies up to simultaneous SU(2) conjugation.

This is genuinely a bounded-loop description, with a precise qualification.
Write Q_i=u_i+v_i in quaternion scalar/vector components. The seven u_i,
the 21 dot products v_i·v_j and the 35 oriented triple products determine the
simultaneous SO(3) orbit: equal Gram matrices identify the vector spans by an
isometry; in rank three the triple products fix its orientation, and in rank
≤2 the extension on the orthogonal complement can be chosen orientation
preserving. These invariants are recovered from
\[
 h(Q_i),\quad h(Q_iQ_j),\quad h(Q_iQ_jQ_k)\ (i<j<k),
\]
since h(Q_iQ_j)=u_iu_j−v_i·v_j and
h(Q_iQ_jQ_k)=u_iu_ju_k−u_i(v_j·v_k)−u_j(v_i·v_k)−u_k(v_i·v_j)
−det(v_i,v_j,v_k), in an oriented quaternion basis. The 63 trace values
therefore determine q_H. Compactness gives a continuous descended function
on their image. As a function of the actual links log q_H is analytic.
The longest required concatenated loop has length 10+4+4=18. This does not
assert a smooth extension off the trace image or a finite **linear** Wilson-loop
action. The single-patch reference is not an extensive translation-invariant
construction.

An exact detector on the larger graph is
\[
 W_{F,H}=S_{F,b}-S_{H,b}.
\]
Nested conditional projections and Haar integration by parts give
\[
 \mathbb E_q[W_{F,H}f(V_H)]=0,
 \quad \mathbb E_qW_{F,H}^2=I_{F,b}-I_{H,b},
\]
\[
 \mathbb E_q[S_bW_{F,H}]=I_{F,b}-I_{H,b},
 \qquad \mathbb E_qX_bW_{F,H}=-(I_{F,b}-I_{H,b}).          \tag{34}
\]
It is an actual q-dependent finite-support Ward observable, not claimed to be
a finite linear loop polynomial. Equations (21), (30)–(32) prove that its norm
and detected response grow on the stated small-p sequence. The mechanism is
strictly additional information in a larger graph, not failure to tune the
seven local moments. This improves the earlier decomposition, which had not
separated its local-span and outside-information contributions.
This hierarchy enlarges spatial read graphs within one physical blocking
stage; it is not an induction over successive renormalization stages.

## 8. Relation to the dense-history phase obstruction

`actual_dense_matching_phase.md` at the specified head uses the full raw
labelled history measure, including composed q,c and the signed-seam Pf body,
for arbitrary finite histories with bare m≥0. Its matching/star phase loss and
posterior-score floor concern a different probability object from q_G here.
In its notation, separating the composed fermion map q_comp from the scalar
density q used here, the source-free history factor is
\[
 f_{\rm hist}=\det(c)^{1/2}
 \frac{\operatorname{Pf}(C_f[D_W(m)+q_{\rm comp}^Tc^{-1}q_{\rm comp}])}
      {\operatorname{Pf}(C_f)}.
\]
Its dα also contains the bare Wilson weight, every real intermediate field,
all original site-then-bond tag likelihoods and every preceding normalized
gauge kernel. The q_comp,c use the actual signed-seam Q_i/√3 and I/3 contacts
on their expanded incoming fields. At m=0 the Pfaffian polynomial is retained
even at a singular history. Nothing in the present one-stage proof replaces
that factor by the direct-block f of (1).

For any nonzero scalar reference r(Z), exact extraction has
\[
 \frac{d\mu_Z/r(Z)}{D_0(Z)/r(Z)}=\frac{d\mu_Z}{D_0(Z)}.    \tag{35}
\]
Thus scalar extraction alone leaves that raw normalized-history total
variation unchanged. This algebra does not imply a divergence for an
integrated Majorana coefficient or prove (T); (T) was established separately
on the real, fully integrated actual scalar marginal. Observable-specific
integration/regrouping can behave differently. No partition zero is inferred.

## 9. Immutable sources and precise use

All repository links below refer to actually read sources. The input sources
are evidence premises at their stated scopes, not declarations of C15 closure.

| Source | Pin, location and use |
|---|---|
| Original physical law and late subsequence | [all_active_incident_score_20261201.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/cliff40_20261126/04/renko_november_generated_admission/all_active_incident_score_20261201.md), §§ Original sources, Concentration, Sharp order. Its earlier internal input 0a5c150… is its own provenance, not the present head. |
| Dense raw-history distinction | [actual_dense_matching_phase.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_dense_matching_phase.md), Original measure, score proof, scope. Used for §8 only. |
| Original tags, predictor, normalized dice | October `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, [YM/RG/Block.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L44), likelihood 47–51, noise 68–72, chosen 123–136, noise_mass 146–155. |
| Actual covariance | Same October pin, [YM/Branch/Covariant.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Covariant.lean#L13), translation/tag permutation 13–34 and same-tag gauge covariance 56–67, under the native Branches receipt. |
| Direct physical Pf and all sources | [odd_ratio_and_complex_tube.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md), lines 40–60, 95–125, 149–182; equations (2),(7),(10)–(13). W5 science origin a901387556ac578738baa8c5e0c5360bcc865656. |
| Actual predictor comparator | #208 `3cae3ae77c5606b1be91e309bfd443b83778d612`, [coarse_lift_reference.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/coarse_lift_reference.md#L21), §2 lines 23–33; [actual_local_rms_bridge.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L88), §§4.1–4.3, including original fine marginal and AP coarse translations. |
| November recipient premise | QCD `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, [proof/YM/QCD/Garden/Shrine.lean](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Garden/Shrine.lean#L13), Offer 13–20, Engine 46–57, kind 74–85; [Rudder/Grove.lean](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Rudder/Grove.lean#L44), price/span/paid 44–46, Fractal 54–59. These require actual complete priced families. No theorem is transferred merely from the present scalar Fisher calculation. |
| Frozen C15 criterion | `b1ad828db63243a62941cc7416fe970710ffc654`, [catalog.md C15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md#c15), complete quantitative step, every next input, full source normalization. Unchanged. |

Read-only coordination checks included main AGENTS, November priority,
COORDINATION, CONTRIBUTING, relevant briefing/index, and live Issue #138 with
its existing #273/#274 division. No ownership, regulator or scientific score changed.

## 10. Verification and remaining scope

The companion `verify_finite_range_scalar_reference.py` uses only Python's
standard library and exact rational arithmetic. Its actual execution receipt
and independent AI review are in `finite_range_scalar_reference_review_20261202.md`.
The checks cover finite graph/cycle/electrical identities, quaternion derivative
and adjoint identities, and the scalar lower-bound algebra. They do not
numerically evaluate the physical fine/tag/Pf integrals. The analytic proof of
those integral statements is §§1–6 above.

No lean/lake executable was available in this environment; no Lean file,
formal PASS or full project build is claimed. No new package was installed.

The obstruction concerns a fixed bare direct stage and a range-dependent
small-p regime of the original real scalar marginal. General critical signed
mass, later interacting W, fixed-p range growth, a uniform statement over the
whole changing calendar, common complex tubes and full Majorana source/hull
prices remain open. It does not exclude a reference with growing or unbounded
determining support, a different error norm/scaling, or a separately proved
small-field-only construction. C15 and Issue #138 remain open.
