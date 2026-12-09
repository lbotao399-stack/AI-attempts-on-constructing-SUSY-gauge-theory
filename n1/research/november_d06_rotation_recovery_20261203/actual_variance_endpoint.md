# R96. Mixed-sided Dirac band estimate for the complete bare scalar, including the variance endpoint

D06 (Issue #300, PR #303), original strict-subpole Wilson–Majorana, human operator Renko6626. Research author: native OpenAI Astra `r96_sobolev_referee`. The author independently reviewed an earlier proof, Git blob `5080c733f72bee26304f6e6da128f2bc74f3f0b2`, but **does not independently review this new extension**; it requires a distinct reviewer. Input PR #303 `1f02ecbbed2306fee0cb969367dcc5fd732badad`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. No Codex. This new argument does not use an L^3 endpoint by interpolation. The new conclusion is the full, same-law finite-cutoff mass-mark fluctuation in every fixed 3/2≤p<3, strictly stronger than an exponent with an arbitrary loss. It does not show physical far mixing or continuum rotation.

## Common corner, projection and domain

Use the original all-AP Wilson D=m+W+K, H=γ₅D in the actual R93 gauge tree based at x, H₀ its free comparison with identical mass/seams, β=4log N/K_cal, m∈[−b₂/β,−b₁/β] with fixed 0<b₁<b₂ strictly subpole. Write E=E_x for fiber injection, O=γ₅ on that fixed 12-dimensional fiber, G₀=H₀⁻¹E, Y=(H−H₀)G₀. The law μ_r is the actual positive compressed R78 law, blob `69cec95f49d52927e6a12e564e7cd27e2de68d43` under the same calendar; write Γ for the common native good event and A={s_min(D)≥c/β}⊇Γ. μ_r(Γᶜ) is superpolynomially small; q_r is bounded by Cβ² everywhere and agrees on Γ up to superpolynomial error with half the real spin-color trace of the actual local inverse. The gated inverse operators below are used only on A, zero elsewhere without evaluating an inverse. No conditioning of a signed measure; all L^p norms in the proof are on μ_r. Constants depend only on the strict margins, calendar, fixed fiber, and the indicated fixed p, not N,β,x or m. For finite cutoff output of the original signed functional use only the native R78 fixed compatible jet comparison, not moments of an unbounded inverse on Γᶜ.

R93 `actual_rectangle_scalar_comparison.md` blob `97e38095f5fa689a67004e551421ca3c2316e42f`, §3 (4) gives on A the **exact** decomposition into s₀=flat source, traced first Born B (||B||_p≤C_p β⁻¹), and a second Born term Σ_s R_s. The dyadic [s,2s) partition of |H| ranges from c'/β at or immediately below the inverse floor to a fixed upper stencil bound. Put P_s=1_[s,2s)(|H|), Y_s=P_sY. For all s define the scalar
```
R_s = 1_A · (1/2) Re Tr_f [Y_s* H⁻¹ Y_s O].
```
In the sum cross terms vanish by spectral orthogonality and commutation with H⁻¹ on A. No positivity of R_s is used; Tr_f is the finite fiber trace. R92 `actual_rooted_green_comparison.md` blob `55194eedbca562472f73a3b4018121023c26d23e` §3 and R93 §3 imply ||1_A ||P_s E||_HS||₃≤Cs by the translated local Rumin estimate, while ||G₀||_HS≤C uniformly by R93's free-column decay.

The R96 proof at immutable blob `5080c733f72bee26304f6e6da128f2bc74f3f0b2` §§1–2 (NOT its later interpolation conclusion) gives, at any fixed finite t≥2,
```
||1_A ||Y_s||_HS||_(L^t) ≤ C_t β⁻¹ᐟ² s^{1/(2t)}.        (1)
```
Indeed the topology of inputs is: R94 `actual_reflected_strip_moments.md` (4), blob `cf11ba11c3c2b4897555913fa5e36de0b4096aee`, times R93's free row ⇒ ||Y_z||_(L^t;HS)≤C_tβ⁻¹ᐟ²(1+d)^{-2−1/t}. Deterministic actual P_s:ℓ^{4/3}→ℓ² costs C√s by duality of R92 `actual_mass_energy_split.md` blob `31304e5e7e779bdabe0a9babdd3c18642a537c34` §2. Spatially split Y **before** P_s at R=ceil(s⁻¹ᐟ²) and use Minkowski at t≥2 on each part. The inner and outer costs are C_tβ⁻¹ᐟ²√s R^{1−1/t} and C_tβ⁻¹ᐟ²R^{-1/t}, proving (1). This upper bound imposes no t≤3 restriction; the low Rumin bound on P_sY squared in L^{3/2} is a *different* use of t. For s≥1≤fixed upper bound simply use C_tβ⁻¹ᐟ².

## Replace just one occurrence of the mismatch

The exact identity Y_s=H P_s G₀−P_sE (R93 §3) is applicable to either matrix slot of the same R_s. Since H is Hermitian and commutes with P_s, the gated trace becomes
```
R_s = (1_A/2) Re Tr_f [ (G₀* P_s Y_s − E* P_s H⁻¹ Y_s) O ] .
```
This step retains the gamma matrix, both signs of the spectrum, and the original same-history field. Use |Tr(X* Z O)|≤||X||_HS ||Z||_HS ||O||_op and ||O||_op=1. Write ||·|| for HS on the displayed columns. Together with the unswapped formula the following two simultaneous **absolute, fieldwise** majorants hold on A:
```
2|R_s| ≤ (||G₀|| + s⁻¹ ||P_sE||) ||Y_s||,
2|R_s| ≤ s⁻¹ ||Y_s||².                                     (2)
```
Thus the mixed estimate is on the genuine *quadratic* same-history remainder itself, not an attempt to apply cancellation or positivity to a separate signed first-resolvent scalar.

Fix 3/2≤p<3, let 1/t=1/p−1/3, so 3≤t<∞. At s≤1, apply ordinary same-history Hölder in (2) with exponents 3,t to the second term of its first line; the powers s from the Rumin bound and s⁻¹ from the inverse cancel exactly. In the G₀ term use the weaker monotonicity ||1_A ||Y_s||||_p≤||1_A ||Y_s||||_t (μ_r is probability). For the second line apply (1) at 2p. This gives
```
||R_s||_p ≤ C_p min(β⁻¹ᐟ² s^u, β⁻¹ s^(−v)),
u=1/(2t)=1/(2p)−1/6>0,     v=1−1/(2p)>0,       u+v=5/6.   (3)
```
For s≈1 or higher there are only O(1) dyadic bands, costing O_p(β⁻¹) by the unswapped bound; the estimates cost no probability of an exceptional conditional law. Take S≈β^(−3/5), rounded by a factor at most two and lying strictly between the protected floor c'/β and 1. Sum first estimate at s<S, second at s≥S. Both are geometric with respectively positive u and v:
```
||Σ_s R_s||_p ≤ C_p (β⁻¹ᐟ² S^u + β⁻¹ S^(−v) + β⁻¹)
              ≤ C_p β^{−(2/5+3/(10p))}.                     (4)
```
Indeed S^{u+v}≈β⁻¹ᐟ². In particular the constants deteriorate as p↑3 due to the lower geometric sum, so (4) does NOT claim the endpoint p=3. Restoring the O_p(β⁻¹) traced first Born term on Γ and bounded q_r−s₀ on its complement adds no loss. Thus (4) holds for ||q_r−s₀(m)||_p, uniformly in all the stated strict masses. In particular
```
p=2: t=6, u=1/12, v=3/4;   ||q_r−s₀(m)||₂ ≤ Cβ^(−11/20),
                              Var_{μ_r}(q_r) ≤ Cβ^(−11/10).
```
This estimate has **no ε or logarithm**; it does not rely on extrapolating the first-resolvent estimate to L³. At p=3/2 one recovers β^(−3/5); p=1 still uses the earlier separate R96 bound β^(−2/3).

## Consequence and limits

Use the distinct R96 L¹ / integrated mass-pressure estimate at the same strict interval: normalized mass average of M_m=max_k Ĉ_m(k) and M_m at the enlarged-interval R87-refined positive-fraction selection are O(β^{1/3}). For each mass the unnormalized Fourier covariance of the centered positive μ_r scalar is nonnegative and Σ_h|C_m(h)|²≤M_m Var_{μ_r}(q_r). The uniform p=2 estimate in (4) makes this **O(β^(−23/30)) without ε** at the common selection and for the normalized mass average of the per-mass squared sum. Jensen gives the same bound on the squared sum of the averaged per-mass centered kernel. Not a Fourier supremum bound at an arbitrary previously fixed or tuned mass, nor a covariance of a mixture with uncentered between-mass fluctuations. This endpoint does not enlarge the 1/12 near-window exponent again: that window is set by the L¹ pressure rate. No estimate for interacting q–q at fixed nonzero physical separation, far angular remainder, full graded D10, tuned Ward trajectory or scoring change follows.
