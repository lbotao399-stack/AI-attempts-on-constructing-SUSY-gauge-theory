# Gauge-covariant zero-mode finite-difference bound for the raw FD cutoff defect

27 December 2026 UTC. Signed 947_breaking_scope. Research only; no grades or repo changes. Source inputs and actual field conventions are those of np-raw-FD-descendant-EOM-match-dec27.md §§1–3, np-cubic-probe-index-selection-dec27.md and root's np-index-four-minimal-kernel-dec27.md §§1–2. Literal normalized overlap D=(1+Γ signH)/2, H=Γ(W−1), W=B+K. Uniform Safe gap on the actual collar (including all-axis AP spin signs), bounded H, gauge-periodic shifts. This strengthens the raw degree-four signed wedge diagnostic but does not determine physical cubic mixing.

## 1. A deterministic bound valid on every admitted gauge field

Use physical weighted lattice norms ||v||²_{2,a}=a⁴Σ_x |v_x|². Let T_μ be the unitary covariant shift, including AP spin signs. Put P_μ^±=T_μ^{±1}−I, ∇_μ^±=a^-1 P_μ^±. Write A_j(v)=(Σ_{ordered μ_i,±} ||∇_{μ_1}^{±}⋯∇_{μ_j}^{±}v||²_{2,a})^1/2, A_0(v)=||v||_{2,a}. Ordered derivatives need not commute. For adjoint curvature tensor F use the same covariant shifts but gauge-periodic sign.

 B=Σ_mu(1−(T_μ+T_μ^-1)/2)=+½Σ_mu P_μ^+P_μ^−,
 K=½Σ_mu γ_μ(T_μ−T_μ^-1)=a γ·∇_c,
 W=B+K=Σ_mu [(-1+γ_μ)P_μ^+/2+(-1−γ_μ)P_μ^−/2].

Indeed P^+P^−=2−T−T^-1 ≥0. Gamma matrices commute with covariant shifts, W* is also a finite sum of P, and H²−I=W*W−2B. Consequently

 ||Bv||₂+||(H²−I)v||₂ ≤ C a² A₂(v),

where C depends only on dimension/spin matrices, not links or volume: W*W is a finite linear combination of ordered pairs of covariant differences. No smoothness, gauge choice, or commutator estimate is used.

The exact half-overlap identity is 2D=I+(W−I)|H|^-1. Define bounded continuous f(t)=(t^-1/2−1)/(t−1), removable at t=1. With the Safe gap the norm ||f(H²)|| is bounded uniformly. Thus

 2D−K=B+(W−I)f(H²)(H²−I),
 ||(2D−K)v||₂ ≤ C a² A₂(v).

For exact kernel v, Dv=0:

 **||γ·∇_c v||₂ ≤ C a A₂(v).**

This is the direct useful noncommuting gauge-covariant residual estimate. It controls only the Dirac-contracted derivative, not all derivatives individually. It does not presume that chirality alone forces γ·∇_c v=0.

Also Av_μ−I=(P_μ^++P_μ^-)/2=−P_μ^+P_μ^-/2, with ||(Av−I)v||₂≤Ca² A₂(v), and ||∇_c v||₂≤C A₁(v). These exact identities include AP boundary wraps; gauge covariance and field-product Leibniz in a local chart remain valid.

For arbitrary admitted gauge, the near-one Wilson-gap expectation lemma for chiral kernel v gives a² A₁(v)²≤C δ (δ appropriate plaquette defect), plus a weaker uniform fixed-gap bound. This does not control physical A₂ or make a A₂ small. Trivial estimate A₂≤C a^-1 A₁ would merely bound a A₂ by A₁. Do not infer physical convergence from the uniform Safe gap alone.

## 2. Strong smooth-family discrete elliptic regularity

Fix one smooth connection on a smooth bundle over a fixed physical torus, exact edge refinements, fixed all-axis AP spin. More generally allow a family with uniformly bounded smooth local connection/frame derivatives in a fixed finite atlas of charts with positive inner margins. For every fixed integer m, all normalized lattice zero modes of D along sufficiently fine exact-edge refinements have a uniform ordinary local discrete H^m bound, hence uniform covariant A_j for each fixed j≤m.

Proof in detail. On chart with smooth gauge frame and inner cutoff χ, extend the local connection multiplied by a fixed smooth cutoff to a globally smooth connection in a trivial bundle on the torus; use a larger cutoff τ identically one near χ. Its exact links are uniformly I+O(a), and every fixed j ordinary coordinate finite difference of U−I in physical units is O(a), by smooth holonomy ODE and its derivatives (on a finite atlas constants uniform). Denote literal extended overlap D^e_a and flat AP overlap D^0_a.

Use ordinary translations S of lattice sections (including spin wrap) and discrete coefficient operator variation δA=(S A S^-1−A)/a. The Wilson H differs from H0 by O(a) in operator norm, and each fixed j iteration of δ on H (j≥1) is O(a); same for H². Use uniform positive spectral gap and a common constant c* bounding H² above, sign H=H c*^-1/2 Σ_n c_n(1−H²/c*)^n, c_n≤1 and norm of parenthesis ≤r<1. The series and every fixed number of coefficient finite differences are norm-convergent: product difference expands by replacing at most j factors with δ^k and translating the others; each summand bounded C_j(1+n)^j r^{max(n−j,0)}. For j≥1 at least one link/H coefficient difference is O(a); for j=0 compare extended and flat by exact telescoping powers, bound O(a) n r^{n−1}. Consequently

 ||δ^j ((D^e_a−D^0_a)/a)||_{ℓ²→ℓ²} ≤ C_j, j≥0.

Here differences can use ± shifts and different coordinates; translated factors preserve norms and the same gap. The exact operator/product difference rule ∇(A f)=(S A S^-1)∇f+(δA)f then proves that (D^e_a−D^0_a)/a is bounded H^m_a→H^m_a with constants independent of a. Discrete H^m_a norm is the ordinary Fourier norm with multiplier (1+|hat p|²/a²)^{m/2}, hat p_μ=2sin(p_μ/2) for dimensionless AP lattice momentum; equivalently all ordered ordinary differences up to order m.

Flat D^0 symbol has squared singular value [1+(B(p)−1)/sqrt((B(p)−1)^2+Σ sin²p_μ)]/2 (normal overlap). It vanishes only at p=0: at Wilson corners other than 0, B−1>0, and away from corners sin² nonzero. Near zero its ratio to |hat p|² tends 1/4. Compact Brillouin zone gives ||D^0(p)||_{sing}≥c |hat p| uniformly including AP modes. Fourier estimate and the bounded difference above yield

 ||f||_{H^{m+1}_a} ≤ C_m (||D^e_a f/a||_{H^m_a}+||f||_{H^m_a}).

Commutator estimate: for any fixed smooth cutoff χ, [χ,H]/a is a bounded finite stencil since every shift costs (χ(x+a)−χ(x))/a, and its coefficient differences of every fixed order are bounded. [χ,H²]/a likewise by product rule. Applying the sign series commutator telescoping and then finite differences gives uniform coefficient bounds on [χ,D^e]/a exactly as above, hence H^m→H^m bounded.

Patch assembly. Express v in the local frame of τ, cut off and extend τv by zero. D^e(χv)=χ D^e(τv)+[D^e,χ]τv. On the support of χ, D^e(τv) agrees with D_original v=0 up to exponentially small operator error: each sign polynomial term of propagation radius 2n+1 stays within the common chart where τ=1 for n<c/a, and the remaining sum is O(e^-c'/a). Applying m ordinary lattice differences costs at most a^-m times a fixed power of a^-1, still exponential; compact inner chart frames smooth and bounded. Thus ||χ D^e(τv)/a||_{H^m}≤C_{m}a^-m-1 e^-c'/a ||v||₂. The commutator bound costs ||τv||H^m. In a finite atlas, such larger-cutoff local norms are bounded by sum of the globally chosen local partition norms at order m, because transition matrices and fixed cutoffs have uniformly bounded finite differences. At m=0 the weighted norms sum bounded by normalized ||v||₂=1. Applying the elliptic estimate patch by patch inducts m to m+1. This proves uniform smooth-family discrete higher regularity, without assuming smooth convergence of the eigenvectors or a spectral gap in D itself. No inverse of D enters.

For a pointwise version of §1 in an inner chart, apply its identity to extended τv. Analytic functional calculus f((H^e)²) is bounded in H^m: apply the same gap-uniform convergent series/finite differences (f is analytic on positive spectral interval). W^e*W^e and B^e are O(a²) from H^{m+2}→H^m using smooth link derivative bounds. Thus ||χ(2D^e−K^e)τv||H^m≤C a²; χD^eτv exponentially small. Dividing by a gives local ||χ γ·∇_c v||H^m≤Ca. Discrete Sobolev H^m→ℓ∞ for m>2 has constant uniform in a on fixed-volume torus: Cauchy in Fourier with Σ_{p}(1+|hat p|²/a²)^−m bounded, since |hat p| comparable to physical momenta on principal zone and AP minimum harmless. Hence the projected Dirac defect on every normalized zero mode is uniformly O(a) pointwise on the fixed smooth refinement; all its covariant average defects and the smooth F average defects are O(a²). This is stronger than just L² compactness for zero modes of the fixed smooth family.

## 3. Saturated exterior determinant: uniform conditional expectation criterion

In charge−4 sector with exactly four negative chiral zero modes use physical weighted orthonormal frame v_1,…,v_4 of K. Let A_j(K)=max_{||v||₂=1,v∈K} A_j(v). Let F_j=A_j(F) for the physical clover curvature tensor, including its projected spin coefficient; fixed common F normalization can be retained as an overall factor. For the raw finite E_cut row from prior note, smeared by f and with physical derivatives:

 |E_cut(f)|_K| ≤ C||f||∞ [a F_0 A_2(K)+a² F_1 A_2(K)+a² F_2 A_1(K)].

This follows from physical lattice Cauchy-Schwarz for the three terms separately: F times contracted Dirac residual, ∇F times Avv−v, AvF−F times ∇v. The 2D/a term is zero on K. Clifford/chiral projections are fixed bounded matrices; upper dotted epsilon is donor inverse lower. Tensor and color contractions give only a dimension-dependent factor. No smoothness for this estimate.

For a cubic conjugate g smeared on a separated compact profile, each three-row exterior coefficient on normalized v_i is bounded by C||g||∞∏||v_i||_{L³,a}. Discrete Kato inequality for unitary shifts gives ordinary scalar difference of |v| bounded by covariant difference of v; ordinary finite-torus H¹→L⁴ (uniform discrete Sobolev, e.g. multilinear interpolation with positive scalar norms' cell comparability) then interpolation with L² bounds L³ by C(1+A₁(K)). The exact top wedge of the smeared residual one-form and cubic three-form therefore satisfies

 |[E_cut(f)|_K ∧ T†(g)|_K]_top|
 ≤ C||f||∞||g||∞ [aF_0A₂+a²F₁A₂+a²F₂A₁](1+A₁)^3.

The constant allows all finite spin/color/permutation factors. This is physical weighted-basis notation: the orthonormal basis in counted lattice ℓ² is e_i=a²v_i, so every bare zero-mode slot row in counted frame has extra a², and a four-slot determinant has a^8, apart from all explicit profile-sum and fermion normalization powers. Do **not** ignore those factors in a physical coefficient. For example a microscopic row evaluated with physical profile measure a⁴ and one counted e_i has a² times the displayed (v_i) row. The actual physical source z_B,z_T can contain cutoff-dependent powers; compute the net scalar from the exact source continuation. This lemma only controls the geometrical determinant after its declared normalization.

On fixed smooth minimal-index family of §2 F_j,A_j bounded all fixed j, so physical determinant O(a) uniformly, even for point probes via the pointwise estimates. This proves suppression of the classical cutoff mismatch for that family; no strict nonzero finite determinant required. It complements the smooth local BPST minimal-kernel existence but does not assume a continuum instanton saddle distribution.

For full interacting ensemble, use the actual positively oriented minimal-kernel mass saturation probability μ_sat on ν=−4 with density w e^-βW [m²]Pf / its integral, as in prior root note. Adapted quaternionic kernel orientation makes |Pf'| agree with [m²]Pf for uniform mass variation restricting to identity on K. Therefore the absolute **signed** raw discrepancy, divided by Z0, is at most T_{-,N}(β) times the μ_sat expectation of the right side, multiplied by the exact common scalar S_{BT,N} converting physical weighted-basis rows to the chosen microscopic/source normalization. Diagonal neutral norms and Gram projection still require their own matching.

A rigorous sufficient interacting supplier is

  |S_{BT,N}| T_{-,N}(β_N) E_sat[(aF₀A₂+a²F₁A₂+a²F₂A₁)(1+A₁)^3] →0

in the actual fixed-volume cutoff normalization order, followed by the selected volume limit, together with bounded/nondegenerate common Gram and any higher-label compensation. This is a weighted moment condition, possibly replaceable by tightness plus uniform integrability of the product. Mere smooth-field density, positive mass pair at finite N, gap estimates, or fixed-N Laplace image do not prove it. Even uniform geometric moment estimates independent of a would not suffice if S_BT T diverges too rapidly; the normalization is explicit. Conversely the original rough cutoff measure may have large F_j or kernel A₂, so stronger smooth-family regularity is not an assumed typical-gauge property. A blocked smooth geometry proof would additionally need exact raw-to-blocked zero-mode/curvature-source comparison. No actual physical coefficient f or continuum lower bound claimed.

Signed: 947_breaking_scope.