# UNREVIEWED R96 alternative: deterministic magnetic Sobolev square-root smoothing for the actual Wilson mismatch

D06 Issue #300 / PR #303, strict Wilson–Majorana, human operator Renko6626; native Astra, no Codex. This *replaces only the upper-band calculation* in R96 candidate next_q_high_band.md, blob 62dad9bcca274465a40c63e818042ad63f5d8939; it strengthens the exponents and removes the endpoint loss in the raw L^{3/2} mark bound. Same frozen input 2286956a15a144cd5ce5f389c6e08ebf2136f033, original acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2, native R78 69cec95f49d52927e6a12e564e7cd27e2de68d43, R92 55194eedbca562472f73a3b4018121023c26d23e and 31304e5e7e779bdabe0a9babdd3c18642a537c34, R93 97e38095f5fa689a67004e551421ca3c2316e42f, R94 cf11ba11c3c2b4897555913fa5e36de0b4096aee. No dependence on an R95 new result, Maxwell approximation, or positivity of the original signed measure. Unlike the R95 Born-tail result this is a bound on the *full bare scalar*, not just its first Born insertion. It is still not a physical-distance estimate for connected q–q. Requires independent audit and finite checks before publication.

## 1. Deterministic ℓ²→ℓ⁴ bound on the genuine low Dirac band

Use R92/R93's notation: H'=γ₅D' is Hermitian at each field in the tree frame, D'=m+W'+K', W' the positive covariant nearest-neighbor Wilson Laplacian, K' skew-adjoint (Euclidean gamma matrices commute with gauge transport). AP signs are part of the unitary edge transports; rooted frame transformations are unitary on site fibers. With counting-measure ℓ^p and torus graph d, on the whole lattice

    <v,W'v> = (1/2) Σ_{(z,w) positive edges} |v_z−U_zw v_w|².

If alternative normalization of the one-step W uses a fixed constant, all ensuing inequalities only change that constant. For P_s=1_[s,2s)(|H'|) and v in its range,

    <v,W'v> = Re<v,D'v>−m||v||₂² ≤ (2s+|m|)||v||₂²,      ||D'v||₂=||H'v||₂≤2s||v||₂.    (A)

For the dyadic bands kept on G={s_min(D)≥c/β}, s≥c'/β and |m|≤b₂/β, so 2s+|m|≤C s. The positive spectral bound holds for these s on every field; the gate is used later for the inverse. There is no estimate on gauge-dependent curvature, electric kernel, or {|H'|,W'} commutation in (A).

For completeness the scalar periodic four-dimensional lattice inequality in counting normalization is

    ||f||_{ℓ⁴} ≤ C(||∇ f||_{ℓ²}+N⁻¹||f||_{ℓ²}),                               (B)

with constants independent of N. A direct proof: periodically extend f to Z⁴ and interpolate multilinearly on the unit cubes to a continuous F on R⁴. On a single cube the L⁴ norm of that polynomial controls (and is controlled by) the ℓ⁴ norm of its sixteen nodal values, by finite-dimensional norm equivalence on the space of multilinear polynomials (a polynomial of zero L⁴ norm vanishes at all corners). The integral of |∇F|² is bounded by a universal multiple of the sum of squared nearest-neighbor nodal differences in the cube, since each partial derivative interpolates the associated edge differences. Likewise the integral of |F|² is bounded by the nodal squared sum. Apply the ordinary homogeneous 4D Euclidean Sobolev inequality ||φ||_{L⁴(R⁴)}≤C||∇φ||₂ to φ=χ F, where χ equals one on one full periodic fundamental block, vanishes outside a fixed multiple of it, |∇χ|≤C/N. The number of copies used in the upper bound is uniformly finite, and the lower bound for the nodal ℓ⁴ norm follows from that central block. Approximation of the piecewise smooth compactly supported φ in W^{1,2} is harmless. This proves (B), including the necessary zero-mode correction. No continuous lattice gauge interpolation is invoked.

Apply (B) only to the ordinary nonnegative scalar f_z=|v_z| in the fiber Hilbert norm. The lattice reverse triangle gives |f_z−f_w|≤|v_z−U_zw v_w| including cut edges. Therefore (A), (B), and N^-1≲√s for s≥c'/β, β=4log N/K, give

    ||P_s||_{ℓ²→ℓ⁴} ≤ C√s,      ||P_s||_{ℓ^{4/3}→ℓ²} ≤ C√s.                     (C)

Use v=P_s w and ||v||₂≤||w||₂; duality uses self-adjointness of P_s and ordinary sitewise dual pairing for finite-dimensional spin-color fibers. Crucially (C) holds for any right input w and on every field, not only in expectation or for independent w. For a finite-rank matrix of right inputs, applying (C) separately to each of the fixed 12 columns costs at worst a universal finite-fiber constant when replacing the column ℓ^{4/3} by the ℓ^{4/3} of the sitewise Hilbert–Schmidt norm. This dimension is independent of N,β. No higher differentiability of projectors is needed.

## 2. Apply (C) to the same-history source, before taking its inverse

Use Y=(H'−H₀)H₀⁻¹E_x. R94's actual adjoint strip bound and the flat R93 column give for each finite a≥2,

    || ||Y_z||_HS ||_{L^a(μ)} ≤ C_a β^{-1/2}(1+d(x,z))^{-2−1/a}.                (D)

See first R96 candidate (2) for the uniform hopping argument including cut neighbors. Fix 1≤p≤3/2, t=2p. Truncate the source to d≤R and d>R, 1≤R≪N. By (C) and mixed-norm Minkowski, since t≥2>4/3,

    || ||P_s Y_near||_HS ||_{L^t(μ)}
       ≤ C√s (Σ_{d≤R} || ||Y_z||_HS ||_t^{4/3})^{3/4}
       ≤ C_t β^{-1/2}√s R^{1−1/t}.                                           (E)

One 4D shell d≈D costs O(D^{4−(4/3)(2+1/t)}) before the outer 3/4 power; the exponent inside is strictly positive for t≥2, so no log. For the far part first use contractivity on each history and orthogonality of disjoint *spatial sites of unprojected Y*. By triangle in L^{t/2},

    || ||P_s Y_far||_HS ||_t ≤ (Σ_{d>R} || ||Y_z||_HS ||_t²)^{1/2}
                                  ≤ C_t β^{-1/2} R^{-1/t}.                    (F)

No spatial supports are assumed after projection. Take R=max(1,ceil(s^{-1/2})), which is far smaller than N on all relevant bands. At 0<s≤1 both bounds (E),(F) are ≤C_t β^{-1/2}s^{1/(2t)}; the bounded set s≥1 is harmless, with a universal constant adjustment. Hence

    ||1_G ||P_sY||_HS²||_p ≤ C_p β^{-1} s^{1/(2p)},        1≤p≤3/2.            (G)

The upper-band argument in fact remains valid for any fixed p≥1; the stated restriction comes from the independent lower-band Rumin estimate. No loss on the 3/2 endpoint in (G); only L³ moments of Y_z are required there. This route improves on the l¹ near bound 3/(7p) without any estimate of products of Y_z with density of a random projector.

## 3. Full scalar and downstream rates

R93 (5), from the independent low-band identity P_sY=H'P_sH₀⁻¹E_x−P_sE_x, uniform free-column HS norm and ||1_G ||P_sE_x||_HS||₃≤Cs via R92 local Rumin, gives ||1_G ||P_sY||²||_p≤Cs² for every p∈[1,3/2]. On G only, the H'⁻¹ inverse in the quadratic term costs s^-1 per band and cross bands vanish since they commute with H'⁻¹. For an arbitrary c'/β≪S≪1 use the low bound for s<S and (G) above S; the dyadic geometric sums cost ≤C_p[S+β^-1 S^{−1+1/(2p)}]. Include the actual O_p(β^-1) traced first Born term and restore R78 bounded q_r with sp errors on/off good in the usual order, not an untruncated inverse on bad fields. Choose S=β^{-1/(2−1/(2p))}, rounded to a dyadic threshold. Then at every strict mass,

    ||q_(r,x)−s₀(m)||_p ≤ C_p β^{-1/(2−1/(2p))},      1≤p≤3/2,
    ||q_r−s₀||₁ ≤ C β^{-2/3},       ||q_r−s₀||_{3/2} ≤ C β^{-3/5}.               (H)

Variance: interpolate at L² between L^{3/2} in (H) and fixed L^{p′}, p′<3 sufficiently close to 3, whose R93 norm is ≤C_{p′}β^-1/2√(1+logβ). The limiting interpolation coefficient of the first bound is 1/2; taking p′ close enough then absorbing the log yields Var(q_r)≤C_ε β^{-11/10+ε}. No endpoint ε=0 is claimed here. Signed restoration is only via bounded compatible R78 source comparisons, not a claim of signed conditional moments.

Apply the identical R92/R94 undivided pressure and R87 common positive-fraction mass selection corollaries from next_q_high_band §3 with the *replaced* L¹ estimate: the mass average of M_m=sup_k Ĉ_m(k) and its value at the refined common mass are ≤C β^{1/3}; prescribed fixed masses do not gain that Fourier bound. By positivity of Ĉ_m and normalized Parseval, mass-average of Σ_h |C_m(h)|², analogous common selected sum, and by Jensen Σ_h |avg_m C_m(h)|² are ≤C_ε β^{-23/30+ε} (11/10−1/3=23/30). Covariances are centered in each mass separately. R61's normalized near angular bound now permits T=floor(a^{-1/2}β^{-1/12−η}) with residual O_F(β^{-4η}) at the same selection/averaging, because its factor is a²T⁴ M_m. The unobserved far angular/conditional intermediate physical window remains, as do tuning and continuum matching; these are powers of β∼log N, not physical a powers. Projecting a singular band of H' is not projecting the OS thermal transfer operator.
