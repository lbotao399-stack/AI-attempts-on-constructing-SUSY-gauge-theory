# R161: the literal exact-curl Maxwell reader has a slow-mode Poisson bound for D06's dense mask schedule

D06 Issue #300 / evidence PR #303; original Wilson–Majorana scope, operator Renko6626; independent native Dot slower-bilinear mathematical lane. Input f71546baa721343e05a7aaf329976b0ff4e0a821, unchanged frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Inputs: literal_flat_maxwell160.md 0826684d33eeaa6944e099370c4fe84be869b6dc §§1–2, mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c, mask_gap_review154.md 6f163c716e4761f1edce4de00e525286f8649507 (exact four-color construction), transported_heat_ward158.md 3999db9b06897ba1766b2f9f4e16ce38a6bc39f0 §1 (actual orbit and coverage), relative_dense_heat157.md c20b65dc98efb3ad37268d173e7770dd4aedcece §4, dense_emission_gain160.md 8af4d645b8319a5ab081bc6004d0513cfdaf20c1 §5, and historical gaussian_block_poisson_benchmark.md for the earlier different Feynman-gauge massive Gaussian regulator. No Codex or change to routes/acceptance.

**Result and boundary.** In the genuine free quadratic curl law of the literal Wilson flat coefficient, using the same *geometrical dense mask orbit* as the interacting D06 heat, the auxiliary first-chaos loss is exactly a scalar multiple of the lattice transverse Laplacian on exact curls. Its second chaos is noncommuting but has an exact Dirichlet factorization. The R160 literal flat mass reader lies in its inverse domain at a uniform poly(β)(1+log N) squared cost; its normalized retained slow variance is therefore O(poly(β) δ²). This strongly pays the first physical scalar angular band **for the comparator**. It is not a result comparing the Wilson and Maxwell update kernels. For actual transfer only a source-specific finite H⁻¹ comparison suffices at first-band exponent, and §5 states that unproved requirement precisely. No D06 closure or marked-interacting source claim.

## 1. Actual quotient Gaussian and exact dense-mask innovation space

Use N-periodic, three-color real additive stored links in L² space V₁ and oriented plaquettes V₂, with ordinary counting inner products, one choice μ<ν per orientation, and the literal lattice curl d:V₁→V₂. The gauge gradients and harmonic constants form ker d. The Maxwell random field F=dA has law of (2/√β) ξ with ξ standard Gaussian on E=im d; this is precisely R160's covariance 4β⁻¹Π_ex. AP seam phases are in the original fermion q_x whose flat quadratic coefficient Q_x is being read; they do not change this periodic free gauge curl. One can use any linear section of the additive gauge quotient, with no Gaussian or precision assigned to the pure gauge variables. No IR mass or independent longitudinal components are introduced.

For a dense editable set S of geometric stored links, let P_S^link be the coordinate projection onto those links and all colors. Holding the exterior **link class** fixed means observing [A|_{Sᶜ}] in the quotient of the exterior coordinate space by restrictions of ker d. The kernel of this observation on the global quotient is exactly im(d P_S^link): indeed if an exterior difference is the restriction of some element of ker d, subtract that element before taking the global curl. Conversely a difference supported in S vanishes in that exterior observation. This linear map of finite-dimensional spaces gives a Gaussian conditional fiber whose centered innovation, in ξ coordinates, is the orthogonal projection onto im(d P_S^link). Equivalently, at the level of gauge-invariant observables one is resampling the Gaussian link coset while holding an actual chosen exterior representative. The two descriptions agree because any two representatives of the same exterior class translate the inside by the restriction of the same global kernel element. No quotient of a non-Gaussian probability is used below.

Every edited link occurs in precisely six plaquettes, with incidence ±1, and no two edited links occur in the same face. Thus distinct geometric columns d e inside S have disjoint support, and color duplicates are orthogonal. On E the conditional first-chaos innovation projection is exactly
    R_S = (1/6) d P_S^link d*.
Indeed it is the sum of the orthogonal rank-one projections onto these columns. This is the key direct improvement over assigning a scalar gauge-fixed mass to the longitudinal/zero modes.

Take the actual R154/R158 schedule: choose one of the four dense masks c_i(x)=T(x)+(ω+s(x))α_i in F₄, then the whole-mask translation/proper-cube image, with s=Σ_k(x_k mod 2) and T=Σ_k α_k(x_k mod 2), ω²=ω+1. The four colors partition the stored links at each proper image, including reversed orientations, so the equal inclusion probability is exactly θ=1/4, and E_S P_S^link=θ I₁. The derivation also works for any translated/permuted equal-coverage mask ensemble with θ bounded below, not assumed for an arbitrary fixed-color in isolation. With L=dd*|_E we obtain the exact identity
    A₁ = E_S R_S = (θ/6) L.
The Fourier symbol of L on each exact-curl fiber at nonzero fine momentum k is ℓ(k) I, ℓ(k)=4Σ_μ sin²(k_μ/2). This follows from d(k)=z(k)∧·, z_μ=e^{ik_μ}−1, and d(k)d(k)* being |z|² times projection onto the exact two-forms. At k=0, the exact fiber is zero. Everything is finite real initially, or complexified for convenient Fourier notation.

## 2. Noncommuting exact second-chaos inverse

An actual Gaussian conditional expectation with the held class above is second quantization of I−R_S: for the normally ordered generating exponential of ξ, integrate out the independent innovation, and then compare quadratic coefficients. This preserves the centered second chaos. Under the Wick tensor isometry (a constant √2 for symmetric tensors), the loss of the average of the genuine Gaussian conditional projections is
    A₂ = B−C,       B=A₁⊗I+I⊗A₁=(θ/6)D,      D=L⊗I+I⊗L,
    C=E_S R_S⊗R_S.
For commuting factors R_S⊗I and I⊗R_S the 0,1 eigenvalues give 0≤R_S⊗R_S≤(R_S⊗I+I⊗R_S)/2. Hence B/2≤A₂≤B. Do not infer squared inverse ordering. Instead set M=(L⊗L)^(1/2), U=L^(-1/2)d:V₁→E (partial isometry), and T_S=(1/6) U P_S^link U*. Then
    C=M E_S(T_S⊗T_S) M,             0≤T_S≤I_E/6.
Since B is a function of both L factors, ||B⁻¹ M||≤C_θ by 2√(xy)≤x+y, and ||M B⁻¹/²||≤C_θ by xy/(x+y)≤min(x,y) and the fixed bound ∥L∥≤16. It follows that ||B⁻¹ C B⁻¹/²||≤C_θ with no volume, range or mass factor. For u=A₂⁻¹ v,
    ||B^(1/2) u||≤2 ||B^(-1/2) v||,
    ||u||≤||B⁻¹ v||+||B⁻¹ C B⁻¹/²|| ||B^(1/2)u||,
by the form inequality and u=B⁻¹v+B⁻¹Cu. Thus
    ||A₂⁻¹ v|| ≤ C_θ [||D⁻¹ v|| + ||D⁻¹/² v||].                (1)
These inequalities hold for *all* second chaos tensors, including the exchange-symmetric subspace; they do not assume C and B commute.

## 3. Literal flat source satisfies the inverse price at every external momentum

Use the R160 literal Q_x=Σ_{p,p',c} V_x(p,p') F_p^c F_{p'}^c with Σ|V_x|≤poly(β), complete reads of radius O(polyβ), and subtract its Gaussian mean. Re-express in ξ and Fourier normalize each link or face mode by V^(-1/2), V=N⁴. The two-internal-momentum tensor of Q̂_k=V^(-1/2)Σ_x e^(-ik·x)(Q_x−E Q_x) is supported at p+q=k; every orientation/color coefficient has magnitude ≤poly(β)/√V. Indeed Fourier expansion of each local product gives V^-1, the outer centered Fourier normalized sum of its translates contributes √V times the exact conservation delta, and an exact-fiber projection has norm one on each leg. Equivalently bounded rooted curl coefficients already include the two low-momentum zeros of the link Hessian; there is no use of an unwhitened flat microscopic propagator at p=0.

For s=1/2 or 1,
    ||D⁻ˢ Q̂_k||² ≤ poly(β) V^-1 Σ_{p≠0, k−p≠0}
                               [ℓ(p)+ℓ(k−p)]^(-2s)
                  ≤ poly(β) V^-1 Σ_{p≠0} ℓ(p)^(-2s).
For each shortest integer representative n of p in 2π/N units, ℓ(p)≥c|n|²/N². Group into max-norm j≥1 shells with O(j³) representatives. The inverse first-power sum is O(1), the inverse second-power sum O(1+log N), uniformly over all external k including k=0 (not an internal zero). Thus (1) proves
    sup_k ||A₂⁻¹ Q̂_k||² ≤ poly(β)(1+log N).                    (2)
The weaker source dual norm has an even simpler proof: A₂≥(θ/12)D and duality give sup_k ||A₂^-1/2 Q̂_k||² ≤ polyβ, no log N needed.

## 4. Quantitative first-band dynamical benchmark

With θ and N as above, R160's δ=a^(4/3), and arbitrary t≥0, the retained Maxwell diagonal covariance obeys
    sup_k ||1_[0,δ](A₂) e^(-tA₂/2) Q̂_k||²
               ≤ poly(β)(1+log N) δ².
The same holds for any smooth window bounded by one having support in [0,δ]. This uses the spectral theorem, (2) and the fact that this exact centered comparator q is in second chaos, not that powers of the conditional expectation commute with translations before the schedule average. At K=a^(1/5) β^(-1/30−η), the physical H4 price of the entire retained comparator sector (no signed cancellation needed) is bounded by C a^-2 K⁸ δ² poly(β)(1+log N)=a^(34/15) poly(β). Here the grid shell count is O(P⁴ K⁴), quartic weight O(K⁴), and the true outer normalization is a^-2 P^-4. More generally the complete comparator heat alone has sup norm² ≤polyβ(1+log N) min(1,t^-2), using max_{λ≥0} λ² e^-tλ; for t fixed to R157's a^-41/30 β^-2 this also physically pays. This does not assert absence of a low Gaussian spectral band, only small source overlap with it.

## 5. One energy-dual, rather than inverse-squared, comparison suffices for actual transfer

Write A_W for the actual original Wilson–Majorana dense loss and q̂^W_k its common selected-mass scalar. A form transfer would suffice for its R157 unmarked first band without first comparing the normalized marked affine derivative or proving a nonlinear global Poisson inverse. For each physical mode in that band, suppose there is a linear map T from true tests to centered comparator tests such that for all u in the actual retained slow sector,
    |<q̂^W_k,u>_W−<Q̂_k,Tu>_G|
          ≤ L_N ||A_W^(1/2)u||_W + ε_N ||u||_W,
    ||A_G^(1/2)Tu||_G² ≤ L_N² ||A_W^(1/2)u||_W² + ξ_N ||u||_W².       (3)
Uniformity in these u and k is essential; L_N≤polyβ is allowed. Since A_G is the genuine comparator loss, its constant sector is irrelevant and the comparator second-chaos dual norm above bounds |<Q̂_k,Tu>| by polyβ ||A_G^(1/2)Tu||, even if Tu is not pure chaos. Taking the sup over the unit ball in the true slow band gives projected overlap at most polyβ(√δ+√ξ_N)+ε_N. Thus it suffices to prove that last expression is o(a^(1/5) times the inverse logarithmic budget when needed); in particular ξ_N≤a^(2/5+ζ), ε_N≤a^(1/5+ζ) with any fixed ζ>0 suffice along this calendar. Full uniform control outside the true slow band, strong two-sided norm-equivalence of inverse operators, and squared inverse comparison are unnecessary. This gives a concrete diagnostic for an interacting local lift or integration-by-parts construction; (3) is **not supplied** by the status of R95 local smooth weak-chart moments, R154 strong conditional gap, or R155 star covariance. In particular purely logarithmic *absolute* errors in the retained source or pulled-back form do not pay the requested limit. One may instead attack the signed projection directly. No assertion of (3) or complete physical D06 is made.

One precise way to obtain the second half of (3) is through a source comparison coupling rather than a pathwise inverse. For any joint law of the true and comparator fields with these exact marginals, set Tu=E[u(U)|Z]; this contraction is well defined even when u is only L². For each **same schedule index** S, let P^W_S and P^G_S be the two actual exterior projections. The exact split
    (I−P^G_S)Tu = (I−P^G_S)T(I−P^W_S)u
                           +(I−P^G_S)T P^W_S u
shows
    ||A_G^(1/2)Tu|| ≤ ||A_W^(1/2)u||
                     +(E_S||(I−P^G_S)T P^W_S u||²)^1/2 .
The first term uses contraction and E||I−P^W_S||² on the same mask orbit, and then Minkowski in the direct integral in S. The defect vanishes for an exterior-respecting coupling in which the conditional distribution of the true exterior given Z depends only on the comparator exterior. It suffices to pay its root-mean-square on the retained actual u (not all true observables). Merely matching marginal means of a finite plaquette set supplies neither this exterior condition nor the first line of (3): conditional law of the whole true held exterior and coupling of the actual rooted q-weight must both be controlled. In particular a joint gauge chart whose root transport reads edited links outside the corresponding held set cannot claim the zero-defect conclusion without a separate comparison.
