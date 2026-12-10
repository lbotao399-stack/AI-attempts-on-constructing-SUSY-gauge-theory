# R126: the true soft mass band needs a near-unit canonical correlation across disjoint Wilson slab histories

D06 Issue #300, PR #303 (source head d6863d68586da9d0604deeb7cf992270c492806a). Wilson–Majorana; operator Renko6626, native Dot Astra mathematical author, no Codex. Main 30547abd7e244914dc7db866fa854e93794b83bb; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Original even-period AP measure and compatible fixed/joint physical calendars, strict subpole, literal additive scalar, centering at each mass before averaging. No route, score or credit changes.

**Result.** Work at the prescribed W~a, W≥2π/N, W→0. Cover the time circle by alternating disjoint slabs of thickness d comparable to the complete R78 read R=O(beta² log beta), **each containing the entire spatial torus**. For each of two unit-budget actual compact mass packets and its two marginal projections, only the part of the normalized marginal score in parity-to-parity canonical correlations
[
       \rho \ge 1-C_D(dW\log N)^2
]
can carry the physical forward weight V_p([cW,CW])/W, up to o(W²). A source-weighted inverse moment of order **any 1+epsilon** for the complementary-slab projection generator, polynomial in beta, would suffice, without a microscopic conditional density lower bound or global mixing estimate. Neither small near-unit source overlap nor the inverse moment is established. Compared with the joint-only energy selector in R125 this is a different property: a necessary nearly shared *statistical feature of disjoint histories*, not a sharp filter on the physical gap, valid even on a fixed physical torus. R79 used microscopic hypercubes, a general near-angular core, and a weaker remaining rate scale for its generator. Here the full-spatial update is allowed because only time separation enters. Its rates are auxiliary, **not** Wilson transfer energies.

## 1. A genuine separated two-sided packet with no normalization loss

Use R78 compressed_gibbs_heatbath 69cec95f49d52927e6a12e564e7cd27e2de68d43 (finite positive Wilson representative mu_r and its marginal score); R101 separated original physical transfer; R120 soft120 and R125 sector125 75126a179723d814f457bcee18e511b6274cae48 / spectral_filter125 e802ee0039d2eef6e62c4b1daf56017bcc660d4c and audits. Q_t is the actual centered normalized transverse real sine or cosine sheet of local additive mass q_r with read R. Below sum both profiles. Choose a fixed 0<kappa<1/8 and b=floor(kappa/W), so bW→kappa, R≪b, 8b<N/2 cofinally. The two compact packets F,G are
[
 b^{-1/2}\sum_{j=0}^{b-1}(Q_{-b-j}-Q_{-2b-j}),\quad
 b^{-1/2}\sum_{j=0}^{b-1}(Q_{1+b+j}-Q_{1+2b+j}).
]
G is the time reflection of F in the bond 1/2. Neither packet is a fundamental lift or a conditional winding mark: both are explicit adjoint-only source functions. Each time coefficient vector has squared sum 2, each spatial profile has squared norm at most one. Their individual variances at any mass are bounded by twice the full compact Fourier covariance supremum M_m (or use their elementary poly(N) sup bounds). At common selection/allowed per-mass average M_m is poly(beta) by the stated source budget. No division by a slab partition. All pairs in the cross reading are at fine clock separations >=2b+1 and <=6b−1, so both arcs clear all contacts. The R101/R120 genuine signed-to-compact comparison costs sp, including polynomial prices from summing terms. Writing H_b(z)=1+z+...+z^(b−1), q=exp(−h), the **exact original** two-arc multiplier on strict eigenpairs for the real profile is
[
 b^{-1}\{q^{2b+1}H_b(q)^2(1-q^b)^2 +q^{N-2b-1}H_b(q^{-1})^2(1-q^{-b})^2\}.
]
Ties cancel. Both terms are nonnegative; the first alone is >=c' b on h∈[cW,CW], since bW→kappa, q^(2b+1)≥c', H_b(q)≥c'b and 1−q^b≥c'>0. No claimed sharp spectral stop band. In particular V_p/W ≤ C sum_profiles ⟨F,G⟩_mu+sp with the previous fixed directed-to-real normalization if needed. Averaging a whole unit-ℓ² box, not just using two individual adjoint sheets, gains the b in the physical comparison **without** a factor b in their variance budget.

## 2. Temporal finite propagation for a whole-space Gibbs update

Partition stored links by the time coordinate of their base, into cyclically consecutive slabs of temporal widths d to 2d, d chosen >=10 times the maximum action and mark diameter plus offsets; take d=O(R). The number of slabs is even (choose 2 floor(N/(2d)), distribute remaining <2d slices across the cells; cofinally widths <=2d). Let E and O denote the unions of even and odd slabs. They are complementary disjoint coordinate sets, regardless of crossing-link endpoints. Write P=E_mu[.|E], Q=E_mu[.|O], K=(P+Q)/2, A=I−K on real L². Conditional on each kept color all resampled components are independent, exactly: the positive finite-range density against product Haar has no term meeting two different resampled slabs. Each conditional marginal of a touched slab uses only fixed opposite-color variables within R of its boundaries. Unused components integrate to one. Consequently one application of K to a bounded source with a time read set I enlarges that read by at most C d in clock distance. For two sources whose reads are separated by >C d, ⟨F_1,A F_2⟩=0 by the expected conditional covariance identity and slab factorization. This remains true irrespective of their spatial extent. No bound on a susceptibility at fixed exterior, in particular no weak chart, is used.

For any real polynomial p of degree <=L with p(0)=1 and 0<=p(A)^2<=I, write 1−p(x)^2=x D(x), deg D<=2L−1. Pick L=floor(c_0 b/d), small absolute c_0>0. F and D(A)G have reads separated by >Cd, because their circular distance before expansion is >=2b−2R; coefficients need not have manageable sizes. Thus ⟨F,G⟩=⟨p(A)F,p(A)G⟩ exactly. This identity uses a polynomial of the actual conditional projections, not a replacement of either compact source by a presumed physical-transfer observable. No ring of approximate signed comparisons is ever multiplied by large polynomial coefficients: the only compact-to-signed comparison was at the original packet.

**Soft multiplier with no artificial log in inverse-moment target.** Write x=sin²(theta/2) in [0,1]. Let g_n(x)=|sum_(j=0)^(n−1) exp(ij theta)|²/n², a real polynomial in x of degree n−1 by cosine expansion; g_n(0)=1. The geometric-sum formula gives 0<=g_n<=min(1,1/(n²x))<=2/(1+n²x), with the first bound used at zero. For any fixed integer t>=1 take p=g_n^t and n=floor(L/t) cofinally. Cauchy–Schwarz + arithmetic mean gives the genuine resolvent budget, v running over F,G and both real profiles,
[
 V_p([cW,CW])/W \le C_t \sum_v \langle v,(I+(b/d)^2 A)^{-2t}v\rangle + sp.                 (1)
]
Constants absorb the fixed comparison between n and b/d. Any 0<s<=2t may replace 2t on the right. At each finite N the density of mu_r is strictly positive on the full compact product, hence equivalent to product Haar. A zero mode is measurable in both disjoint coordinate sets, so is constant; all four v's are centered. If the actual inverse quadratic moments sum_v ⟨v,A^(-s)v⟩ ≤poly(beta) for some fixed s>1 (choose t with 2t>=s), (1) would give O(poly(beta)(dW)^(2s))+sp=o(W²), on both calendars; extending to the allowed mass average requires that averaged quadratic moment. This is an implication, not proof of a finite uniform inverse norm. Gauge invariance of these score vectors is preserved by the projections, since the partition fixes link labels and the exact physical symmetries act sitewise. Uniform invertibility on all functions is unnecessary.

## 3. Actual conditional marginal scores and a near-unit shared subspace

For cutoff 0<delta<1/2 use instead p(x)=T_L((1+delta−2x)/(1−delta))/T_L((1+delta)/(1−delta)), R79's finite first-kind Chebyshev estimate. It has p(0)=1, |p|<=1 everywhere, and |p(x)|<=2exp(−2L sqrt(delta)) for x>=delta. Let delta=(C_D log N/L)^2=o(1). Since all packet sup norms are poly(N), choose C_D large to bound the fast sector by N^(−D), D>2 (or arbitrary fixed D). Then
[
 V_p/W \le C\sum_v\|1_{A\le\delta}v\|^2+o(W^2).                  (2)
]
The physical comparison sp is uniform under polynomial costs, so no unbounded functions are transferred through TV. The last error uses W≥2π/N.

Unlike a generic unsolved slow-spectrum cut, this one has a concrete statistical interpretation. Put B=P+Q−I=I−2A. B² commutes with P and Q and restricts to PQP on range P, QPQ on range Q, by multiplication of idempotents. These two are the squared singular operators of conditional prediction between the disjoint color histories: C:range P→range Q, C u=Q u, C* w=P w. Put D_E=1_{PQP≥(1−2delta)²} on range P, D_O analogously. For U=1_{A≤delta}v, define w as K^(-1)U on this high-K subspace (bounded by 1/(1−delta)). Then Pw=D_E Pw, Qw=D_O Qw using the B² commutation. Since Kw=U,
[
 \|U\|^2=\tfrac12(\langle D_E P v,P w\rangle+\langle D_O Q v,Q w\rangle),\qquad
 (\|P w\|^2+\|Q w\|^2)/2=\langle w,K w\rangle\le\|U\|^2/(1-\delta).
]
Cauchy–Schwarz yields
[
 \|U\|^2\le [\|D_E P v\|^2+\|D_O Q v\|^2]/[2(1-\delta)].       (3)
]
The projected inputs Pv,Qv are **normalized marginal real mass scores** of these actual parity histories: differentiate the finite compact likelihood for the ± box mass tilt and then its coordinate marginal at zero. The exact conditional mean may use full fundamental links; unlike the bare packets themselves no reduction of these predictive sigma-fields to adjoint links is assumed. Full Wilson gauge invariance and the source symmetry are retained; this is a necessary near-unit canonical spectrum *with mass overlap*, not merely all nearly predictable functions. In particular if one can exclude such overlap up to o(W²) on these two disjoint histories, (2)–(3) pay this whole band. No exact nonconstant shared mode at any fixed N does **not** yield a rate on approaching unit singular values as N grows. Estimates do not claim independence of the two sides, any conditional spectral gap, or closure of D06. Other hard/soft channels, tuned critical source and common Euclidean hierarchy untouched.

**Validation scope.** Soft126.lean certifies the noncommutative two-idempotent singular-square identities and the scalar canonical-price/divisor inequalities plus two-arc positive sewing. verify_soft126.py checks actual original input pins, finite genuine Markov conditionals with alternating slab updates, exact canonical identities including centered nontrivial singular direction, packet thermal traces with ties/returns, and Fejér polynomial bounds. Neither file formalizes the full Wilson uniformity or asserts the unproved source-weighted inverse estimate.
