# R144 — controlled first field derivative of the exact covariant horizontal projector

Original Wilson–Majorana D06 Issue #300 / PR #303; input bb0ea8110175cdcb8a7bbdfe9d25ead068a1c24b; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Operator Renko6626, native Dot root, separate AI mathematical/source review. Use actual μ_c compact positive law at every strict admitted real subpole mass. This result uses the separately proved actual **all fixed inverse moments** in the companion small-slab/trap note, not just the good event at a single threshold. No Codex, signed normalization, score or route change.

On the full unanchored stored-edge and site color arrays at fixed field U let B=B_U: edges→sites be the actual gauge divergence of gauss_ward143.md §1, L=BB*, `λ_min` its bottom eigenvalue. Companion small-slab theorem implies P(λ_min=0)=0 and (E μ_c λ_min^-p)^(1/p)≤C_p β for every fixed p>0 eventually. Hence almost everywhere P_h=I−Q, Q=B*L^-1B, is the exact horizontal projection. It agrees as a measurable multiplication with the full direct-integral spectral projection, and reduces the simultaneous translation characters. This is not gauge fixing, a stochastic/OS gap, nor an assertion that completely flat fields have invertible L.

## 1. Derivative with respect to the full compact field, without a factor N⁴

For ε>0 put R_ε=(L+εI_site)^-1, Q_ε=B*R_ε B and P_ε=I_edge−Q_ε. Both Q_ε,P_ε are selfadjoint contractions for every field, even rank-changing ones. The ordinary derivative of the smooth matrix inverse at any link direction is `dR_ε=−R_ε[(dB)B*+B(dB)*]R_ε`, giving exactly
 dQ_ε = P_ε (dB)* R_ε B + B* R_ε (dB) P_ε .                 (1)
This algebra holds for noncommuting matrices and has no inverse derivative of an eigenvector. Where λ_min>0,
 ||R_ε B||=||B*R_ε||≤λ_min^-1/2,
uniformly ε, by the singular value formula s/(s²+ε)≤1/s. Taking ε→0 also gives the exact ordinary derivative of Q there.

Use the same orthonormal product-link left frames as the original Hodge decomposition. At a stored edge e=(x,j), varying it in one of the three orthonormal directions a changes only Ad_(U_e) in the outgoing term at site x. Thus (D_(e,a)B)y has one nonzero site block respectively (D_(e,a)B)*z one nonzero edge block, and their multiplication matrices have uniformly bounded norm (fixed SU2 adjoint derivative). Summing a and e with each site as source of exactly four stored outgoing links,
 Σ_(e,a)|| (D_(e,a)B)y ||² ≤ C||y||²,   Σ_(e,a)|| (D_(e,a)B)*z ||² ≤ C||z||².   (2)
No cancellation or absolute summing over R⁴ link reads; this is the literal one-link gauge star. With (1), applied to a fixed y, the first summand uses (2) at z=R_εB y and the second at P_ε y; the global operator factor B*R_ε has norm≤λ_min^-1/2 in the second. Consequently
 Σ_(e,a)|| (D_(e,a)Q_ε)y ||² ≤ C λ_min^-1 ||y||².             (3)
The connection correction when differentiating an endomorphism in the product-link metric is [Γ_(e,a),Q_ε], with Γ acting only on edge slot e, uniformly bounded because the metric is the fixed bi-invariant SU(2) metric. Sum separately on Γ Q_ε y and Q_ε Γ y; each squared sum ≤C||y||², using the support and contraction, not a bound on the number of links. So for the genuine field-space metric covariant derivative,
 Σ_(e,a)|| (∇_(e,a)P_ε)y ||² ≤ C(1+λ_min^-1)||y||²,          (4)
and the same for P_h where L invertible. The norm on the left is the vector-valued derivative applied to y and then summed, not sum of the operator norms of all the individual matrices. The latter could cost the volume. The same statements are true for Q. This is a first derivative of the projector in the field variables, not of magnetic twist k.

## 2. Actual projected form vectors and the weighted source price

For any unanchored H¹ one-form y with pointwise array norm in L⁸(μ_c), (4) and Hölder, using the inverse moment at p=4/3, give
 ||(∇P_ε)y||₂² ≤ C ||1+λ_min^-1||_(4/3) ||y||₈² ≤ C β ||y||₈².    (5)
Here ||y||₈ means the L⁸ norm of the Euclidean norm of the **whole edge array** in product field space. It is not an anchored one-slot eighth moment multiplied by a volume bound. Product rule, smooth P_ε and contraction give
 ||∇(P_ε y)||₂ ≤ ||∇y||₂+C√β||y||₈.
Since P_ε→P_h a.e., bounded and dominated, P_ε y→P_h y strongly in L². Uniform H¹ bounds at the fixed cutoff give weak H¹ convergence (and closure) to P_h y. Moreover the derivative terms converge in L² for the product rule by dominated convergence, using (4) and the integrable `(1+λ_min^-1)|y|²` from (5); ∇P_ε→∇P_h on the full-rank set pointwise, P_ε∇y→P_h∇y. Thus P_h y lies in the genuine compact one-form domain with
 ||∇(P_h y)||₂ ≤ ||∇y||₂+C√β||y||₈.                         (6)
The finite-cutoff positive smooth density equates the rough connection form closure to H¹. In particular this gives no uniform bounded mapping of the *whole* H¹ domain without an extra Lp hypothesis. The low-band form estimate in low_horizontal144.md does not itself provide this Lp hypothesis, and no such domain claim is made for the low polar transport there.

As a real actual input, for each original on-grid Fourier scalar g_k (including zero momentum), its real/imag normalized profiles have sup≤1/√V and ℓ²≤1, so R134 clip_entropy134.md §3 actual MGF supplies ||g_k||₈≤C√B_m with B_m≥1 the per-mass MGF coefficient (selected Oβ^1/3, separate historical avg Oβ^4/3; use B0_m named there or any larger available envelope). The companion vertical_traps144.md §3's **compact scalar** resolvent Bochner/Duhamel estimate gives for h=|ζ| on the existing θ=120° Hankel contours
 ||d(H₀+ζ)^-1g_k||_(L⁸(full cotangent)) ≤ C(√β/h+h^-1/2)√B_m.
Using this full original source derivative y, (5) gives the genuine slope-operator cost
 ||(∇P_h)y||₂ ≤ C (β/h+√β/h^1/2)√B_m.                     (7)
There is no extra anchor factor: both the norm and the pin derivative proof are in the full unanchored array first, and the original unitary character identification preserves its integrated L² norm. This pays the connection term for differentiating an exact projector against actual on-grid forced bare gradients or fixed any uniformly L⁸-controlled form vector. The bare gradient itself was already exactly horizontal, so (7) is not a new covariance error payment by itself. No L⁸ bound for arbitrary off-grid current derivatives w_i or virtual forcing GY follows. Their spectral reduction remains the distinct physically paid argument in vertical_traps144.md. This new field-domain estimate is a candidate starting supplier for the geometric horizontal current/curvature identity. No proof yet of the remaining shear difference or physical source hierarchy.

**Root finite replay.** Native Lean 4.36/mathlib audit, `lake env lean -t0 -DwarningAsError=true ProjectorDerivative144.lean`, exited 0 for four printed finite declarations (standard axioms/fewer). `python3 -I -B verify_projector_derivative144.py` exited 0, three immutable pin checks, 120 rational noncommuting rectangular regularized derivative/inverse differentials, exact local derivative slot counts in four synthetic array sizes. These are finite identities, not a formal probability or diffusion result. Separate native Astra reviewed (1)–(6), the connection slot count and regularization across analytic rank-drop; companion stationary inverse-tail derivation independently reviewed. The upcoming all-low-wave refinement, if accepted, is distinct from the L⁸ assumption in §2.
