# R141 — the real Wilson mass probes reduce to zero-spatial-momentum Hodge currents; one-insertion estimates

**Issue #300 (D06), evidence PR #303, original Wilson–Majorana.** Human operator Renko6626, native Dot Astra mathematical lane. Input 9ac8eb730357d814d20e935c19adf5f77553bb68; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. Original strict inner-subpole, admitted even all-AP tori, β=4 log N, V=N⁴, a=P/N on the fixed-P or joint P~sqrt N calendars. No change of source, signed normalization, contact, route, or score.

**Result.** Rather than differencing two tiny positive heat responses, one can evaluate the R140 *fast quartic* using a signed fourth-order tensor on just the **zero spatial momentum fiber of the true stationary positive model's one-form heat**. The bounded matrices inserted are directional spatial moments of the **actual gauge-plus-fermion action Hessian**; the endpoints are moments of the actual mass/link mixed derivative. On the every-mass extended clock, the entire part with zero or one such Hessian insertion is physically o(1). At the longer selected/per-mass-centered-averaged clock, of the terms with at most one insertion only the first endpoint derivative on both sides of a second hopping derivative can remain. At the every-mass clock the two-first-current terms are paid too; other multiple insertions remain and need not be small. Zero *spatial momentum of a one-form bundle* is not the constant field configuration, scalar constant eigenspace, or zero *stochastic energy*.

## 1. Actual anchored translation fibers and continuous interpolation

Use R140 `hodge140.md` 14ef665f9fa9043de0063f0fdf6adea6184abf99 §§1–3 for the two probes, source f_x=∂_(m_x)F_c−E∂_(m_x)F_c, clocks s,t and true K; R139 `hodge139.md` 7951a9720f66e1c92a2437038609ba90fe35262b §1 for D=C(1+logβ)^4; R138 `shell138.md` 6bf754a651082b9ff57b44d850b4f1259549b767 §4 for exact H₁=d d*+d* d, split connection and heat; R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96, `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 for F_c, all-field mixed Hessian, finite support R=Cβ² log(2+β), norm of complete action Hessian Cβ. R140 `quotient_clock140.md` bf0508cd7d4ee77ab4ee84146f989119e38eb318 permits transfer of the **complete two-time scalar answer** to the true quotient/local decoded path; do **not** impose a local Hessian on the induced quotient equilibrium. Here the operator is constructed on the stationary positive fundamental μ_c, with genuine signed gauge-observable comparison as before. The stochastic clock is not the OS transfer time.

Use left orthonormal frames on the stored links e=(x,i), and anchor each one-form at x. Write τ_x for translation of a field function, f_x=τ_x f_0; then (df_y)_(x,i)=τ_x (df_(y−x))_(0,i). The all-AP seam convention is absorbed by the native relabeling on closed adjoint traces; these smooth mass marks, scalar density and link metric are torus translation equivariant. For k in (2π/N)Z⁴ the fiber unitary takes an anchored vector u (four link directions of three components each, each a function of the **whole** field in L²(μ_c)) to the one-form V^-1/2 exp(ik·x) τ_x u_i at (x,i). This realizes the whole translation character subspace, not an independence assumption or finite-dimensional approximation. With the normalized positive-sign Fourier source, its anchored gradient is exactly
```
 v(k)_i = Σ_z e^{ik·z} (df_z)_(0,i) .
 H(k)   = D₀ + J(k),             J(k)=Σ_z e^{ik·z} B_z .
```
D₀ (not the Dirichlet price D) is the weighted rough Laplacian plus Ricci acting at index 0, with its natural selfadjoint domain; the connection preserves the stored link slot. B_z includes minus the full Hessian of L=−βE_W+F_c coupling (0,i) to (z,j) followed by τ_z on the input, with the left-frame identifications. Thus B_−z=B_z*, component direction indices included. The kinetic term can depend on every field variable, but never shifts the one-form link index. The bounded J(k) represents the full Hessian multiplication in the actual grid fiber and has operator norm ≤Cβ; ||v(k)||²≤D by R139. Both trigonometric polynomials have fine-torus radii ≤R on enlarging its fixed constant (use unique centered representatives). There is no sum of absolute norms or combinatorial factor R⁴ in either bound.

For k on the continuous real torus denote the **same polynomials** by v(k),J(k). For clarity, the elementary bandwidth arguments below use scalar Bernstein's inequality for degree-R trigonometric polynomials, applied to unit test vectors/duals. Its constant may be replaced by any absolute constant: convolve with a smooth Fourier cutoff identically one on [-R,R], whose differentiated periodic kernel has L¹ norm O_j(R^j) by periodizing the rescaled Schwartz inverse transform. Tensorize in four fixed dimensions. Approximating a maximizing k by its nearest true grid point costs ≤C(R/N) times the continuous supremum; absorb it. Therefore
```
 ||∂_d^j v||∞ ≤ C_j R^j √D,     ||∂_d^j J||∞ ≤ C_j R^j β,   j≤4, |d|≤2.
```
The same estimates for complex displacements |Im k|≤c/R, with fixed constants, follow from the scalar trigonometric polynomial bound ||P(·+i y)||∞≤exp(R |y|₁)||P||∞ (multiply by a monomial on the unit circle and use the maximum modulus principle inside/outside, one coordinate at a time). Real k gives selfadjoint H(k)=D₀+J(k) on the same domain. Interpolate its 16 surrounding grid corners with the usual convex product weights; the difference is bounded by δ=CβR²/N² by the second derivative bound and cancellation of linear increments. As H(k)≥0 at every **grid point**, H(k)≥−δ everywhere real. No off-grid generator is assumed Markov or nonnegative. Also Re H(k+iy) differs from H(k) in bounded form by ≤CβR² |y|² for |y|≤c/R, since the linear Taylor perturbation is skew-adjoint. By bounded perturbation/energy derivative,
```
 ||exp(−uH(k+iy))|| ≤ exp(C u β R²[N^-2+|y|²]).
```
Bounded holomorphic perturbations of D₀ at each cutoff admit a norm-convergent iterated Duhamel series for u>0; all terms involving derivatives of H are bounded.

Define the holomorphic periodic function (inner product conjugate-linear in the first argument)
```
 F(k)=∫_s^t <v(conjugate k),exp(−uH(k)) v(k)> du.
```
At each actual momentum this is EXACTLY K̂_t(k)−K̂_s(k) by d exp(−uH₀)=exp(−uH₁)d. On |y|≤c/R the modulus is at most CtD exp(CtβR²[N^-2+|y|²]). This establishes the required link between the Taylor jet below and R140 without assuming that fourth derivatives are determined by finitely many grid samples. Indeed the continuous Fourier coefficients c_n satisfy
```
 |c_n| ≤ CtD exp[−η |n|∞ + C t β R²(η²+N^-2)]
```
by one-coordinate contour shift, η=B_p log(N)/r. Here t=c_p r²/(βR² log N), r≪N, with c_p chosen sufficiently small for the required fixed tail price as in R138–140. Equivalently for a prechosen clock one can shift at a sufficiently large fixed multiple of its previous locality radius and use a cutoff equal to one through that enlarged radius; R139's cutoff difference is already superpolynomial in its original near exterior. With fixed large B_p and appropriate c_p the sum of |c_n|(1+|n|)^4 on |n|∞≥r is O_p(N^-p), budgeting polynomial powers from η^-1,tD and the fourth moment. At every grid k, F(k) is the DFT of the known torus covariance difference; absolute Fourier convergence gives its periodized coefficients Σ_l c_(h+Nl). Thus χ-weighted fourth moments are indistinguishable from the **unwrapped, unsubtracted** continuous fourth jet to the specified arbitrary polynomial accuracy. No time-dependent wrapping terms are silently dropped. The earlier s contribution to κ is o(1) in R140 by its own smaller radius r₀, not by presuming the entire static covariance short-ranged.

## 2. Exact zero-fiber contact and current decomposition

Use d_A=2 e₁, d_D=(1,1,1,1) and let [z⁴] mean a Taylor coefficient (includes 1/24). By grid symmetry and uniqueness of the bounded-displacement local polynomials under signed permutations, the scalar F(k) is proper-cube invariant (alternatively average its fourth derivatives over the proper-cube orbit; the moment argument gives the same result up to superpolynomially small errors). R140's orbit difference is W with fourth coefficient H₄/4. Consequently
```
 κ_t = 4 a² ( [z⁴] F(z d_A) − [z⁴] F(z d_D) ) + o(1).                (1)
```
One may unconditionally use the proper-orbit average on the right, which avoids any need for an off-grid frame symmetry at a reversed stored link. In fact the full continuous scalar interpolation can have exponentially small wrap ambiguity; (1) for the stated individual directions follows as well since the periodized compact moments are cubically invariant up to tail. No division by small finite mass perturbations; the original measured two-mass response agrees by R140, subject to its stated domains.

For either direction d set v_l=∂_d^l v(0)/l!, J_j=∂_d^j J(0)/j! (j≥1), E(b)=exp(−b H(0)). The exact coefficient for the integral is the sum over l,b≥0 and ordered j₁,…,j_n≥1 with l+b+Σj=4 of
```
 (−1)^n ∫_s^t du ∫_(τ₀+…+τ_n=u) 
    <v_l, E(τ₀) J_(j₁) E(τ₁) ⋯ J_(j_n) E(τ_n) v_b> dτ du .        (2)
```
The simplex has ordinary n-dimensional *ordered time* measure u^n/n!, not Euclidean surface area. Complex phases are carried by the selfadjoint J_j and the endpoint coefficients; no real-part truncation inside an ordered product. The conjugate reflected endpoint in F ensures the correct conjugate-linear expansion. This is exact on the real fiber at zero spatial momentum, not a frozen-background integral. J₁ is the first spatial moment of the actual off-diagonal Hessian; J₂ etc. are the higher hopping vertices. The n=0 term uses the base **interacting** evolution E, not the identity.

For all strict masses, the absolute value of all n=0 terms after the physical multiplier is ≤C a² R⁴ D t. The absolute value of all n=1 terms together is ≤C a² βR⁴ D t², using E contraction, four total derivatives, fixed finite roster. For the every-mass extended r=floor(a^-1/2), the second bound is ≤C D/(β log² N) and the first is smaller for large N. Thus **every quartic contact with at most one explicit hopping insertion is already paid**. This applies to the originally unmatched signed angular combination on every admitted strict mass, not a cancellation between independent noise laws. A further subset of the two-vertex terms is also paid, as follows.

**Independent referee sharpening (separate native Dot Astra Hodge reviewer).** For the repeated first hopping vertex use the artificial linear pencil H+zJ₁ solely to extract an ordered coefficient, not as a Wilson law or a Markov generator. Section 3's diagonal form bound below and completing the real square give, on a unit form vector w,
```
 Re<w,(H+zJ₁)w> ≥ −CβR² |z|² − C√(βδ)R |z|.
```
Thus on the circle |z|=(√(βu) R)^−1, ||exp(−u(H+zJ₁))|| ≤ exp(C+C√(uδ))≤C', since tδ≤C r²/(N² log N)=o(1). J₁ is bounded at each cutoff so the semigroup perturbation is entire, including for small u; the energy estimate does not require that z lie within the range of a genuine twist. The Cauchy estimate on that circle bounds the norm of [z²] by CβR²u. The coefficient is exactly the full ordered E J₁ E J₁ E simplex at fixed u. This does **not** bound each simplex integrand separately. Roster l+b=2, so the endpoints cost R²D and the time-integrated, physically scaled two-J₁ terms cost at most C a² β R⁴ D t²=o(1) on the every-mass clock. The surviving every-mass two-vertex terms have at least one J_j of order j≥2; all three- and four-vertex terms are still retained.

## 3. Longer selected clock: almost all single-vertex contacts also vanish

For R140's longer r=floor(a^-2/3 β^(-15/96−η)), η>0, the n=0 bound is still o(1) by the explicit a power. To bound n=1 first note v₀ comes from the genuine zero-momentum uniform **mass derivative**, not an arbitrary anchored field: the fiber unitary identifies it with d g₀, g₀=V^-1/2 Σ_x f_x. The spectral theorem/intertwining gives
```
 ∫₀^∞ ||E(u)v₀||² du = Var_μ(g₀)/2 ≤ M_m/2.
```
This equality needs only that g₀ is centered and the finite-cutoff connected law has scalar constants as its kernel. No uniform stochastic gap. The R61 common selected or separately centered historical average M_m of order β^(15/16) suffices. With l=0 or b=0 in a single-insertion term, integrate in independent nonnegative τ₀,τ₁ with sum≤t, use Cauchy on the v₀ leg and the pointwise √D R^j bound on the other. Its price is at most
```
 C a² β R⁴ t^(3/2) sqrt(D M_m) .
```
This is O(β^(-3η)(1+logβ)^C)=o(1): a²r³≤β^(-15/32−3η), log N=β/4 and R=O(β² logβ). Average sqrt(M_m) by Jensen only *after* forming each mass's centered response. In particular even the quartic bare dispersion J₄ with both unmodified endpoints cannot by itself carry the unknown κ at the selected clock.

To handle the first-order hopping vertex J₁ even when l,b>0, put H=H(0). For any normalized form-core w the real scalar <w,(H(zd)+δ)w>≥0 at all real z, and its second derivative in z has modulus ≤CβR². Taylor's inequality optimized in z (or the quadratic discriminant) gives
```
 |<w,J₁ w>| ≤ C sqrt(β)R ||w|| (||H^(1/2)w||²+δ||w||²)^(1/2).
```
This also holds for nonunit w by homogeneity. For the mixed estimate use the four complex polarizations of x/√b + i^j √b y, and Cauchy for their sum. Optimize b>0: the infimum of sqrt[(||x||²/b+b||y||²)(Q_x/b+bQ_y)] equals ||x||sqrt Q_y+||y||sqrt Q_x with Q_w=<w,(H+δ)w>. This proves
```
 |<x,J₁y>| ≤ C√β R (||x|| ||H^1/2 y|| + ||y|| ||H^1/2 x||)
                  + C β R² N^-1 ||x||||y|| .
```
There is an immaterial fixed directional factor. The tiny δ is a **grid-fiber interpolation** cost, not a fictitious gap. Now ||H^1/2 E(b)||≤C/√b for b>0. Integrating τ₀^-1/2+τ₁^-1/2 on the two-clock triangle costs C t^(3/2); a boundary of measure zero is harmless. Since l+b=3, even the two-differentiated-endpoint cost for a J₁ term is bounded by
```
 C a² D [ √β R⁴ t^(3/2) + β R⁵ t² /N ] = o(1).
```
Indeed the first term is ≤C D β^(-15/32−3η) R/[β (log N)^(3/2)]; the second is ≤a^-2/3 polyβ/N=o(1) on either calendar. Thus at the longer clock only the n=1 term **l=b=1,j₁=2** is left among all one-vertex rosters. Neither an order claim for this signed angular curvature nor a Poincaré estimate for derivative endpoints was used.

**Debt and next hard calculation.** At the longer clock the remaining tensor is precisely the proper axial-minus-diagonal contraction of the v₁–J₂–v₁ response plus the ordered n=2..4 responses in (2); at the every-mass extended clock only n=2 with at least one order ≥2, or n=3,4. These use a common zero-fiber operator and actual source and action derivatives. They need not vanish individually; genuine dynamical cancellations, possibly between them, are still needed, as is the retained slow angular covariance. This quantifies which one-vertex hypotheses can no longer obstruct κ. No claim of a new symmetry, numerical evaluation, signed diffusion, complete Spin(4) recovery, D10 volume limit or external refereeing. The Lean algebra/exact checks are explicitly finite, not a full formalization of the analytic Hodge/semigroup estimates.

**Author replay (native).** Python 3, isolated `python3 -I -B verify_hodge141.py`: seven immutable source blobs, 768 exact flat embedded-direction Wilson plaquette Hessian cases, 256 nontrivial equivariant translation/fiber checks, 24 noncommuting time-series coefficients against 3,858 ordered simplex words, 30 double-first-current pencil coefficients, 54 scale/balance guards, unique surviving selected single-vertex roster (1,1,2). Lean 4.36/mathlib, `lake env lean -t0 -DwarningAsError=true Hodge141.lean`: seven finite lemmas, only propext, Classical.choice, Quot.sound. First strict build caught redundant tactic combinators; removed them and reran with identical warning policy. Continuous-time elliptic calculus, uniform Wilson analytic bounds and independent source/math review are separate from these finite checks.
