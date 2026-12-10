# R121: the actual fixed soft mass curvature from sparse compact wall scores

D06 (Issue #300; evidence PR #303), original Wilson–Majorana, Renko6626, native Dot Astra. Input 07dd3c7a5f78a164b0e4d498e0819affc06e94b1; frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex, score, new G, or closure. Keep equal even AP periods N, strict inner negative subpole m and beta=4 log N, spatial momentum p on the original periodic scalar grid, and centre **at m** before any permitted mass average. Fixed box and stated joint box are separate; the assertions require the displayed finite-grid conditions. This is not an assumed transfer matrix for the marginal gauge law.

**Result.** At any specified physical Matsubara bin W~a, not just a selected nearby bin, the actual R120 three-point curvature of the complete onsite mass equals the explicitly deconvolved curvature of a single triangular slab-mass score per coarse time slice, measurable on three successive thin compact gauge walls, with additive error o(W²) at an explicit thinning. Every within-wall-conditioning fluctuation and every unwanted Fourier alias is paid, without any mixing assumption. A separate unweighted one-cell score on two successive walls already bounds the true h~W forward band at much sparser, physical-scale wall spacing. Neither remaining wall correlation has been shown small.

## Original source and separators

Inputs: R78 compressed_gibbs_heatbath.md (69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2), R96 variance_endpoint_candidate.md (fe2de8ad9142b770af4af3c92f6054351554e8e0), R99 full_mass_candidate.md (39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d), R101 physical_soft_cone_candidate.md (1ad837ab2a42a257453459555c4b61eae60ca810 §1) and R120 soft120.md / soft_second_review120.md. The complete physical forward mass is that of the original AP transfer X; H is the additive mass log-partition Hessian, including its actual contact. The true compact positive R78 representative has Gibbs density proportional to exp(-beta E_W+F_r) on the native compact links; q_x=∂_{m_x}F_r is its real, local, log-mass score. Both action and q reads have temporal diameter/radius bounded by R=C beta² log(2+beta) with enlarged C. No inverse on bad fields. Write Q_t for the centered q sheet with spatial 1/sqrt(N³) Fourier normalization. A complex spatial mode uses its conjugate covariance, or sum the two real powers. Its clock structure factor is exactly the original 4D positive gauge covariance 0≤Ĉ_q(u,p)≤M_m; M_m=O(beta^(1/3)) at R96 selection or after averaging this per-mass budget. Far distinct times, at shortest distance ≥b_* of order beta² log beta, the H partial Fourier equals the positive-law q covariance up to superpolynomial (sp); their contacts are not identified. The full signed/source restoration uses R101 good-event inverse localization and native undivided complement, not positivity of H for gauge measurements. R115 neutral_candidate115.md (8) identifies the centered original mass per microscopic physical eigenpair with the **sum** of incident native force-plus-quartic insertions divided by -2(4+m); no claim below bounds either piece separately or changes to a conditional force.

Let b divide N, B=N/b, b≫R+b_*, 4bW≤π/2, W=2πn/N positive. Choose scalar clock i and intervals [jb,(j+1)b). Hold every compact stored link whose **base time** is within 3R+3 of a division. Then no interaction or mark hits two open interiors; moreover any q with anchor in cell j that sees an interior sees *only* I_j. The interaction diameter bound includes base/endpoint shifts. Given all held walls S_j the interiors are independent by factorization of the positive density. Each one-cell conditional sum depends only on its two boundary walls (only-wall terms use those walls as well). Source normalization is untouched, S variables themselves need not be independent. The law is stationary under a coarse step b; spatial translation is unchanged. Each coarse scalar mean of a weighted mass sum is literally a normalized marginal first score: couple that sheet profile as a fine additive mass derivative to the R78 log action at that fixed m before integrating interiors. All projections are in this positive compact law. Real and imaginary profiles can be used separately. This exploits the native Gibbs interaction and the complete mass read; it is not deleting selected Fourier test modes or claiming a property of a replacement Gaussian law.

## 1. Fixed-bin unit-coefficient reconstruction (two cells, three walls)

Define box length-b sequence v(t)=1 for t=0,...,b-1, else 0, and h=(v*v)/b on the fine periodic time circle. For each coarse j put T_j=b^(-1/2) Σ_t h(t) Q_{jb+t}, Z_j=E[T_j|all walls], U_j=T_j-Z_j. Source support is exactly two adjacent cells (b>1), and Z_j is the sum of their two conditional cell scores, involving at most S_j,S_(j+1),S_(j+2). For any sequence X_j write S_X(theta)=Σ_l exp(-i theta l) E[conj(X_0)X_l]. By conditional projection S_T=S_Z+S_U. The innovations from different cell interiors are conditionally independent and individually centered. Consequently the covariance of U_j is supported at coarse lags 0,±1 **even when b grows**. Its symbol is α+2γ cos(theta): scalar reflections and transverse inversion give reality (or use the two real sine/cosine sheet powers throughout); in particular α,|γ|≤sup S_T. This contact is not asserted to be zero.

Put x(u)=2-2cos u, A_b(u)=|Σ_(r=0)^(b-1) exp(iur)|²/b². At positive bins A_b(u)=x(bu)/(b² x(u)); use value 1 at zero. Exact cyclic downsampling of these genuine triangular mass profiles gives
```
 S_T(bu)=Σ_(l=0)^(b-1) A_b(u_l)^2 Ĉ_q(u_l,p),    u_l=u+2πl/b.
```
Indeed the Fourier multiplier of h is vhat²/b, and the unnormalized covariance of b-spaced samples of a b^(-1/2)-normalized source supplies the further factor 1/b² relative to |hhat|². The resulting weight is |vhat|⁴/b⁴, as written. Σ_l A_b(u_l)=1 by finite orthogonality, hence sup S_T≤M_m. At each 0<u≤4W the exact deconvolution after dividing by A_b(u)^2 leaves **positive** alias excess
```
 0 ≤ S_T(bu)/A_b(u)^2 - Ĉ_q(u,p)
   = Σ_(l=1)^(b-1) [x(u)/x(u_l)]² Ĉ_q(u_l,p) ≤ C M_m (bu)^4.       (1)
```
At bu≤π/2, distance of u_l to 2πZ is ≥c min(l,b-l)/b for 1≤l<b, and summation uses Σ_l l^-4<∞; no smoothness at the aliased transverse/fine frequencies. Order two on the **mark** was essential to the quartic bound for this positive alias remainder.

Use fine stencil L_f f=f(W)-(1+ρ)f(2W)+ρ f(4W), ρ=[x(2W)-x(W)]/[x(4W)-x(2W)]. Define the computable retained scalar
```
 P_b(W,p)= L_f [ u ↦ S_Z(bu)/A_b(u)^2 ].
 |L_f Ĉ_q - P_b(W,p)| ≤ C M_m (bW)^4.                              (2)
```
In fact for the contact use G_b(v)=sinc(v/(2b))⁴/sinc(v/2)⁴=1/A_b(v/b)^2, with sinc(s)=sin(s)/s continued at 0. Both G_b(v) and cos(v)G_b(v) are even with C⁴ norm uniformly bounded on |v|≤π/2. Taylor after the quadratic gives, using ρ=1/4+O(W²) and bounded ρ, |L_f[G(bu)]|≤C[(bW)^4+W²(bW)^2]≤C(bW)^4 for either function. This kills the full U contribution at the stated price since |α|,|γ|≤M_m. Applying (1) at the three bins proves (2). No positivity or Stieltjes claim about P_b. Pick b comparable to W^(-1/2) beta^(-1/12-η), η>0; eligible powers of 3 are within a factor 3 on the prescribed geometric calendars. Under the stated assumptions M_m(bW)^4=O(W² beta^(-4η)). R120(B) costs O((M_m+B_m)W⁴(1+b_*)⁵)+sp=o(W²) with B_m its O(beta^(1/3)) full genuine transfer budget, so
```
        L_f H = P_b(W,p)+o(W²).                                      (3)
```
For other compatible N only assert the thinning if an eligible divisor exists; (1)–(2) hold for any eligible divisor. At the mass-average read all signs and centering per m; average (or absolute-error budget) only afterwards. The number of held links is O(N⁴R/b), not a full space-time gauge history. They remain compact *fundamental* links. No assertion that short-loop expectations reconstruct the joint score.

## 2. One-cell two-wall certificate directly for the physical band (no fine-grid extrapolation)

Use instead Y_j=b^(-1/2)Σ_(t=0)^(b-1)Q_(jb+t), J_j=E[Y_j|all walls]. Conditional independence gives the *exact* constant discrepancy S_Y-S_J at every coarse frequency, since Y_j-J_j and Y_k-J_k have zero covariance for distinct cells. Use the *coarse* L_c on frequencies bW,2bW,4bW with ratio ρ_c=[x(2bW)-x(bW)]/[x(4bW)-x(2bW)]; it annihilates coarse lags 0,±1 exactly. For shortest coarse lag 2≤d≤B-2 (cyclic index representative 0..B-1), every fine pair in those two box sums has shortest clock distance ≥b+1. Hence their covariance equals the sum of genuine H distinct-time powers up to sp (the factors b and B fit within the established polynomial volume price). Even at fixed volume no fake open arc: keep both genuine thermal arcs and all ties. Extending the far-lag expression formally to the discarded lags in a finite spectral cutoff costs zero because of the stencil; for the unbounded-gap limit use the positive multiplier/lag≥2 justification below.

With h>0 a strict gap, w_p its forward genuine real-profile squared weights and s(h)=4sinh²(h/2), multiplying by the box geometric factors gives
```
 F_b(h)=s(bh)/(b s(h))=(1/b)Σ_(r,t=0)^(b-1) exp((r-t)h).
 L_c S_J = ∫ F_b(h) · [2sinh(bh)(1-exp(-Nh))]
    · (y1-y0)(y2-y0) / [(s(bh)+y0)(s(bh)+y1)(s(bh)+y2)] dw_p(h)
    + sp,     yj=x(2^j bW).                                         (4)
```
For separated cells averaging exp(-dc bh) and its genuine return gives exactly F_b times the two coarse arcs; static terms become a constant in coarse separation, killed since all three bins are nonzero. For each finite truncation the elementary cyclic identity is the R120 identity at B slices. In removing the truncation use dominated convergence on the finite sum of actual preserved lag ≥2 powers (all finite, positive) or monotone convergence on the displayed positive spectral integrand. Never assume an independently finite F_b-weighted equal-coarse-time norm or identify it with an actual contact.

On fixed cW≤h≤CW, c>0, bW≤π/8, one has F_b(h) comparable to b, sinh(bh) comparable to bW, 1-exp(-Nh)≥1-exp(-2πc), y_j and consecutive differences comparable to (bW)². Thus each such original forward weight costs at least c'/W on the right side:
```
   V_i(p;[cW,CW])/W ≤ C L_c S_J + sp.                              (5)
```
As in R120 a single directed complex weight is bounded using both genuine real profiles / the harmless finite sign-average constant. V_i is the normalized single spatial mode (local weight divided **from** V_i by N³). No t=0 additive contact, auxiliary heatbath eigenvalue, or lost b or N factor. Here one may choose b comparable to κ/W (fixed sufficiently small κ and compatible divisors): only O(N⁴ R W) held links, and on a fixed physical periodic box only O(NW) wall times. Formula (5) bounds this strict physical band, not the whole fine L_f, and is not an estimate on covariance of statics. The geometric factor F_b can grow rapidly for very large h; the entire combined integrand, not its factors separately, is used.

**Unpaid quantity.** Actual wall-score curvature P_b=o(W²) (or O(W²)), or the corresponding two-wall band quantity, has not been proven. The scores are normalized conditional expectations, not bare slab actions. Their common-wall gauge variables interact; disjoint interiors do not decorrelate these conditional means. R103 isolated a two-collar reflected *parity difference* for one displaced sheet packet; R109 localized conditional innovations for a four-dimensional angular test. Equations (1)–(5) instead refer to a fixed physical Matsubara L₂, a repeated local source on the coarse clock, and a controlled finite alias/innovation price. No Ward, all-sector H3, trajectory, or continuum conclusion.

Soft121.lean and verify_soft121.py certify the finite algebra and clock normalizations, not analytical Wilson mixing.
