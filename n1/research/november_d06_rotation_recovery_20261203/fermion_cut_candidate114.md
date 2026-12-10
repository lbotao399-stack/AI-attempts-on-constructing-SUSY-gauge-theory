# R114: actual fermionic kinetic-cut and coherent-pair hard clock bounds

Issue #300 / PR #303 D06 original Wilson–Majorana, input dc373320541447891e4dd757f5b19598b9406d34, human Renko6626. Native Dot root, independent review requested. Original all-AP ordinary physical trace, strict inner negative subpole and common logarithmic K_cal=1 calendar of R113; no alternate regulator. This is a hard-frequency supplier for actual one-cut temporal hopping coefficients and a class of same-slice holomorphic-pair sources, not the complete E14 stress or low physical band.

## 1. Exact original midpoint Fock sources

Use the original `all_slab_majorana_transfer.md` blob e43f6139774cd87ca54f764fa8f9705667c8726c, equations (2)–(9),(11),(14), and `source_transfer_theorem.md` blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5, equations (4),(8),(19)–(24), with the actual coherent conventions and Gauss holonomy; both fetched by immutable blob. In temporal gauge, the directed overlap is exp(2κ barψ_t ψ_{t+1}), with the remaining holonomy and AP sign (not a parity trace). The original midpoint operator is X=K^(1/2) Csite K^(1/2), Csite=JJ*, T=J* K J, Y=J* K^(1/2). Here J=(v det B)^(1/2) L Γ(Q), L=exp[-c^T A c/(4κ)], Q=(2κ B^-1)^(1/2), with B and A exactly as in R113 electric_fsum_lead113.md blob 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b. K acts on gauge links only. On the original physical Gauss space, X=Y*Y, T=YY*, same partition Z=Tr X^N. Work with the full Fock occupancy; no color or sector truncation.

Take a fixed local roster of even, gauge-independent, Hermitian Fock polynomials f_x supported in a bounded spatial neighborhood x, bounded total degree and uniformly bounded coefficients (allow a fixed polyβ). Each is required individually gauge-invariant (e.g. onsite color contraction, not a single colored c). For a normalized real profile f=Σ_x φ_x f_x, Σ|φ_x|²=1, f commutes K and preserves the physical space. It is an actual midpoint insertion. In particular the **literal original temporal hopping source** on a single cut is obtained by replacing the coherent factor at x with exp[2κ barψ_t (I+s H_x) ψ_{t+1}], H_x any fixed Hermitian spin matrix tensored with I_color at x, with the original adjoint temporal transport restored in non-temporal gauge. By the exterior-power identity <barξ|Γ(M)|ξ'>=exp(barξ M ξ'), differentiating Γ(I+sH_x) at zero gives dΓ(H_x), precisely f_x in the original midpoint trace. In the original Majorana variables this is the directed Wilson temporal link bilinear (the two directed Majorana hops combine as in (6)); include the original coherent field conversion, not an independent Dirac species. Products at distinct cuts are actual ordered coefficients. At the same cut the true mixed coefficient of a source depending linearly on s equals the product dΓ(H_x)dΓ(H_y) for disjoint spatial supports (since Γ is multiplicative on disjoint blocks), whereas any overlapping labels have explicit local contact fixed by the same exterior polynomial. If instead use exp(s H_x) in the coherent overlap, the spectral powers are the actual derivatives, but this changes higher same-cut jets and is not needed here. We use only the linear physical hopping parameter and explicitly retained local contacts. No assertion that the two-step Wilson E14 temporal stress is this one-step mark.

## 2. Uniform quasi-local relative Fock commutator and one-cut f-sum

Unlike the spatially dependent fermionic square root insertion, f_x in this class has no gauge multiplier. Since f commutes K, on the fixed finite-volume physical space

    [f,[f,X]]=K^(1/2)[f,[f,Csite]]K^(1/2).
    A_x=J^-1 f_x J,    A_x*=J* f_x J^{-*},
    B_x=(A_x+A_x*)/2, D_x=(A_x-A_x*)/2.
    J^-1[f,[f,Csite]]J^{-*}=4 D²+2[B,D],

where B,D are the corresponding φ sums. The scalar (v det B)^(1/2) in J cancels. No volume-uniform norm bound on J or J^-1; all expressions exist at fixed volume. For each original canonical generator near x, conjugation by L^{±1} gives a linear combination of canonical generators with fixed range and O(1) row/column norm (even pair CAR commutator, higher nesting vanishes on the linear factors). Conjugation by Γ(Q)^{±1} gives multiplication by Q^{±1} and their transposes according to annihilator/creator convention. Uniform ||I−B||≤ρ<1 gives the absolutely convergent binomial series for B^{±1/2}, finite-range B, and hence both uniform ℓ² norm and exponentially small ℓ² row/column tails away from x for those linear images. These statements for J^-1 f_x J and its adjoint need no Fock dimension factor: linear CAR norm ≤ row ℓ² norm, fixed-degree products use telescoping and bounded factors. Therefore each A_x and A_x* has uniform norm ≤polyβ and an even Fock approximation supported in radius R about x, operator-norm error ≤polyβ exp(−cR) uniformly in every spatial gauge background. The gauge coefficients of these approximations may depend on distant U, but they are commuting scalar multiplication coefficients; disjoint even CAR supports commute pointwise. Thus for distant x,y (balls radius floor(d/3)) and also near pairs by crude norm,

    ||[B_x,D_y]|| ≤ polyβ exp(−c' d(x,y)).

This holds on full gauge-Fock space and upon restriction to invariant space. In T's normalized positive thermal state the term 4D² is nonpositive, and exponential row sums in the spatial lattice give ν_T(4D²+2[B,D])≤polyβ Σ|φ|², by 2|φ_x φ_y|≤φ_x²+φ_y². The exact positive-eigenbasis bridge Y maps X eigenvector to √λ times its T partner, giving ν_T of the relative double commutator equal to Z^-1 Tr(X^(N−1)[f,[f,X]]). All operators used here are bounded at fixed cutoff, f_x selfadjoint, invariant, no charged intermediate. Thus R113 magnetic_hard_fsum_candidate113.md 40454a5892db045878ed0ca5d14e2d136bc2d4a9 supplies for fixed hard nonzero z(u)=2−2cos u≥c*>0

    0 ≤ C_hat_ff(u) ≤ C_c (c_ff(0)−c_ff(1)) ≤ polyβ ||φ||²,

where c_fg(t)=Z^-1 Tr(X^(N−t) f X^t g), with connected centering if wanted. For the literal linear single-profile hopping mark H=⊕_x φ_x H_x, Γ(I+sH)=exp(dΓ(log(I+sH))) near s=0 and D²|_0=dΓ(H)²−dΓ(H²). Thus the true same-cut contact difference is −ν_X(dΓ(H²)), bounded by ||H²||_1≤C Σ_x φ_x² for onsite H_x. More generally disjoint local blocks have zero mixed contact and fixed overlaps remain bounded. Every other time/position matches the midpoint reading. Thus the true hard symbol (absolute value in source Hessian convention) of this actual original temporal-link occupation/hopping source costs polyβ, not a transverse-volume factor.

## 3. Mixed hard frequencies: the equal-time commutator is necessary

For arbitrary two Hermitian f,g of the above class at normalized real profiles, a naive positive-matrix Fourier Cauchy–Schwarz for c_fg(u) is not valid in general: thermal order matters. Use exact paired arcs instead. With Fourier convention e^(-iut), let i be the larger eigenvalue λ, j the smaller qλ, q in (0,1), s=f_ij g_ji = h+i k (h,k real), d=(1−q)^2+q z. The unordered pair contribution to the hard transform is

    λ^N/Z (1−q^N) [ h(1−q²)/d + k (2q sin u)/d + i k ].       (1)

Indeed the two geometric coefficients are 1/(1−q e^(−iu)) and q e^(iu)/(1−q e^(iu)); the second differs from the complex-conjugated first by −1. Static pairs vanish at nonzero Fourier bins. The imaginary k contact sums to ν_X([f,g])/2 after the weights (with sign for commutator order [f,g]=fg−gf). At hard u put r(q)=2q sin u/d, r(1)=2 sin u/z. The exact cancellation

    r(q)−r(1) = −2 sin u (1−q)^2/(z d)                             (2)

means the constant real k term likewise is charged only to that local commutator (factor 1/i). Here d≥min(1/4,c*/2). Since 1−q^N≤2(1−q^(N−1)) for N≥2, the absolute values of the remaining real and imaginary terms in (1) after removing (r(1)+i)k are bounded by a constant times λ^N/Z (1−q)(1−q^(N−1)) |f_ij| |g_ji|. Sum by Cauchy–Schwarz using the two true self f-sums. The hard bound is therefore

    |C_hat_fg(u)| ≤ C_c [sqrt(D_f D_g) + |ν_X([f,g])|],
    D_f=c_ff(0)−c_ff(1),

including endpoints q=0 by the finite algebra limit. For f,g formed from two possibly different spatial rosters and real profiles, the commutator costs polyβ ||φ|| ||ψ||: local even support makes all disjoint commutators exactly zero, bounded near row/column sums and Cauchy–Schwarz. This proof avoids assuming cross Fourier positivity; requires no commutation of f,g with X or restriction of the physical trace to low occupation.

A directly mixed **original electric/fermionic one-cut** instance is f=Σ_e φ_e R_e/β (R113 original one-cut Casimir) and g=Σ_x ψ_x dΓ(H_x) (the literal original hopping coefficient). They commute exactly on the common midpoint space, including the full Gauss projection, because f acts on links and g on Fock. The R98 physical one-cut Casimir insertion and the modified coherent hopping factor are independent factors of the very same cut kernel, so their actual mixed same-cut derivative is f g, with no missing overlap mark. The spectral proof extends to this unbounded f by absolute series convergence: the actual finite-cutoff ν_X(f²) and ν_X(g²) are finite, so the positive weights λ_i^N |f_ij g_ji| and reverse are summable by Cauchy–Schwarz. R113 proves D_f for the unbounded f in the original eigenspace; D_g is above. The commutator trace is exactly zero: bounded central spin truncations of f commute with g, converge in this thermal L², and justify the sum of ordered contact terms. Thus |C_hat_fg(u)|≤polyβ||φ||||ψ|| for the actual original mixed gauge Casimir/fermion kinetic cut source as well. This is not a mixed literal full temporal clover and E14 stress bound.

## 4. True same-slice coherent-pair source and exact contact, not a naive midpoint replacement

Let A_x be a gauge-independent even annihilator monomial (or finite sum of one fixed even degree d) with gauge-invariant color contraction, bounded local support. Example d=2: sum over adjoint a of c_(x,a,1)c_(x,a,2). Its literal Grassmann source O_x is the same ordered ψ polynomial plus its OS partner with the reversed bar order; include (2κ)^(d/2) in the Grassmann coefficient to match A_x exactly in equation (8). In the fixed compact κ strip this is a bounded normalization, and an unscaled source is obtained by a bounded inverse. With real spatial profile, write A=Σ φ_x A_x. This unmodified real reflection-even source is an actual finite-degree physical source polynomial of the original Majorana family. Its single-slice insertion between the two electric half cuts is, exactly by (8) and [A,K]=0,

    S = A X + X A*.

For t=1,...,N−1 the two-source polynomial trace is Z^-1 Tr(X^(N−t−1) S X^(t−1) S). Expand the four placements and use trace cyclicity to obtain

    C_OO(t)=c_AA(t)+c_A*A*(t)+c_A,A*(t+1)+c_A*,A(t−1).          (3)

For this formula use the **ordered endpoints** c_fg(0)=ν_X(fg), c_fg(N)=ν_X(gf), not a periodic identification when f,g do not commute. At t=0 the original same-slice polynomial O², not S², gives the exact operator A² X + X(A*)² + 2 A X A* by the normal-ordered source map (all monomials even, all Grassmann signs fixed; overlapping repeated indices vanish correctly in same-type monomials). Its trace equals c_AA(0)+c_A*A*(0)+2 c_A,A*(1), exactly (3) including c_A*,A(N−1)=c_A,A*(1). Thus (3) with ordered endpoints retains the literal same-slice contact, even for overlapping supports. If c is represented by its periodic sequence on 0,...,N−1, the t=N−1 term c_A,A*(N) must instead be c_A,A*(0)+ν_X([A*,A]); the t=0 negative shift is taken as c_A*,A(N−1). The extra endpoint contact is essential and local, not an AP spin reversal. Its necessity was explicitly flagged by the independent reviewer and the first exact root replay. No individual colored intermediate is used. Centering adds only a constant at zero clock.

DFT of (3) at nonzero u gives exactly

    C_hat_OO(u)=C_hat_Hu,Hminus(u)+e^(iu) ν_X([A*,A]),
    H_u=e^(iu/2)A+e^(-iu/2)A*, Hminus=e^(-iu/2)A+e^(iu/2)A*.

Both are Hermitian local-Fock-roster sums, real coefficients when split into the Hermitian parts A+A* and i(A−A*). Apply §§2–3 to the two u-dependent rosters, uniformly in u; their norms/commutator cost independent of spatial volume. The additional endpoint commutator also vanishes for disjoint even supports and costs O(polyβ)||φ||². Therefore the actual original same-slice holomorphic + antiholomorphic even source hard symbol satisfies |C_hat_OO(u)|≤polyβ ||φ||² at z≥c*. A general mixed ψ-bar insertion does not reduce to (3); do not replace it by product of individually mapped fields. The onsite example is a gauge-invariant coherent holomorphic pair component, not the onsite scalar mass χ^T Cχ (C is off-diagonal in this temporal spin basis). Nor is it the whole E14 Eq.30 multislab stress.

## 5. Scope for D06

For normalized transverse real cosine/sine profiles, these original kinetic-cut and pair hard symbols pay their own transverse soft-region lattice volume O(W³ polyβ) and hard interpolation O(W⁵ polyβ), W≥c/N, as in R113. Neither the complete mixed/transported E14 electric and fermion tensor nor the donor W⁴ unit-physical budget follows. The appeal to source-specific locality uses the actual Fock Gaussian triangular factors, not the compressed gauge history's supposed reflection positivity. No low physical band estimate, full Ward cancellation, tuned mass/whole-space D10, score or G change. Finite exact and Lean checks accompany the separate analytical proof.
