# R101 candidate: same-history two-endpoint rooted columns give an improved off-diagonal mass-comparison floor

D06 Issue #300 / PR #303, Wilson–Majorana, operator Renko6626. Native Dot Astra derivation of root's two-endpoint proposal; **new candidate, requires distinct independent review**. No Codex. In the original strict subpole, all-AP, genuine positive-transfer setup of R99 (blob `39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d`), an actual off-diagonal inverse-block comparison improves the absolute L² error floor to β^(-11/20), with a separate distance-decaying linear term. Consequence for full local mass and mesoscopic packets (not H3): the growing low-energy window can extend to β^(11/20) g³→∞, instead of β^(1/2) g³→∞.

## 1. One Hilbert space; two covariant column constructions

Use μ_r, Γ⊆A={s_min(D)≥c/β}, H=γ₅D in **the original common coordinates**, with all point injections E_x: C^12→the actual finite spin-color lattice Hilbert space. Gate inverses on A, and use the same actual history for every factor. For each root x, let V_x be the native coordinate-ordered tree gauge from R92–R94, normalized at its own root V_x(x)=I (finite sitewise orthogonal spin-independent color maps). Set H_x=V_x H V_x*, free H₀ at the same bare m and original AP signs. Define extended columns in the original coordinates by
```
F_x = V_x* H₀⁻¹ E_x,       Y_x = HF_x − E_x.
```
Consequently V_x Y_x=(H_x−H₀)H₀⁻¹E_x. V_x commutes with gamma matrices and with every deterministic spatial cutoff. Seam signs are in the original operator; do not transform boundary conditions or choose independently signed laws. If gauges are defined with nonidentity root, include the corresponding right unitary on C^12 in F_x; below the normalized root suffices.

Import the established R93 free point bound, R94 chord and R96 estimates: R93 `97e38095f5fa689a67004e551421ca3c2316e42f`, R94 reflected strip `cf11ba11c3c2b4897555913fa5e36de0b4096aee`, R96 `fe2de8ad9142b770af4af3c92f6054351554e8e0` (1), and the R92 local Rumin/Sobolev bounds `55194eedbca562472f73a3b4018121023c26d23e` and `31304e5e7e779bdabe0a9babdd3c18642a537c34`. For d torus lattice distance and any x,u, uniformly over strict m:
```
||(F_x)_u||_HS ≤ C(1+d(x,u))^-3,
|| ||(Y_x)_u||_HS ||_(L^p(μ_r)) ≤ C_p β^-1/2 (1+d(x,u))^(-2−1/p), p≥2 fixed.
```
These are individual endpoint-rooted row estimates; the pullback to the original common space changes no row norm. All projections P_s are now those of the *same H*, in that common space; V_x P_s V_x* is the actual projection in the x-rooted space. Thus from R96 (1), for dyadic spectral bands s up to 1 and above the floor,
```
||1_A ||P_sY_x||_HS||_p ≤ C_p β^-1/2 s^(1/(2p)).
||1_A ||P_s E_x||_HS||_3 ≤ C s.
```
At fixed s≥1 the right sides are C_p β^-1/2 and C respectively. One never multiplies untransported columns in different rooted gauges, nor applies the inverse outside A.

## 2. A high-spectral exact rewrite and the lower band costs

For w,z in the torus, exact on A:
```
E_w*(H⁻¹E_z−F_z) = −E_w* H⁻¹Y_z.
E_w* P_≥S H⁻¹Y_z
 = F_w* P_≥S Y_z − Y_w* P_≥S H⁻¹Y_z.
```
The second line uses E_w=HF_w−Y_w, H Hermitian and commuting with its own spectral projections and gated inverse. It holds for *independently chosen* F_w,F_z in the common coordinates, no path-concatenation property. Choose S within a factor of two of β^-3/5, a dyadic boundary, above c/β. Add and subtract the lower part of the first term. The resulting exact comparison involves a linear term F_w*Y_z, low first-resolvent ∑_{s<S} E_w*P_s H⁻¹Y_z, low subtraction ∑_{s<S}F_w*P_sY_z and high second-resolvent ∑_{s≥S}Y_w*P_s H⁻¹Y_z. The following are absolute L²(μ_r;HS) bounds, with gates on all terms needing inversion.

* Low first-resolvent: for each band, Hölder exponents 3 and 6 on the *same* history, giving C s^-1·s·β^-1/2 s^1/12. Sum geometrically for Cβ^-1/2 S^1/12.
* Low subtraction, deterministic free-column projection estimate: on A, R92 energy bound for range(P_s) gives ||P_s||_(ℓ^(4/3)→ℓ²)≤C√s (duality of ℓ²→ℓ⁴). With R=ceil(s^-1/2), split F_w before projection. Inner ℓ^(4/3) norm ≤C log(2+R)^3/4 by summing (1+d)^-4 over 4D shells; outer ℓ² norm ≤C/R. Both hold in any root frame because norms are sitewise unitarily invariant. For finite columns the fixed fiber costs only an absolute constant. Thus pointwise ||P_s F_w||_HS≤C√s log(2/s)^3/4. Multiply by the L² bound on P_sY_z from R96 (p=2). Low subtraction costs Cβ^-1/2 Σ_{s<S}s^3/4 log(2/s)^3/4 ≤ Cβ^-1/2 S^3/4 log(2/S)^3/4. Alternatively, R92's per-site L³ bound gives inner projected L³ ≤Cs R and outer ≤C/R, then using p=6 yields the sufficient (log-free) smaller power Cβ^-1/2 S^7/12. Neither uses local translation averaging of a random rooted free column.
* High quadratic: Hölder 4 and 4, both endpoint residuals in their own verified band estimate on the same H; each cost Cβ^-1 s^-3/4, so sum ≤Cβ^-1 S^-3/4. Bands s≥1 cost O(β^-1).
* Consequently the three costs other than the linear term are ≤Cβ^-11/20. In particular the low subtraction is strictly smaller than β^-11/20 even including its log. No logarithmic loss at the leading endpoint.

The exponent balance is β^-1/2 S^1/12=β^-1 S^-3/4, i.e. S^5/6=β^-1/2.

## 3. Direct linear term: distance decay

For the linear term F_w*Y_z no inverse and no spectral projector are present. Apply the deterministic free row bound, Minkowski (not statistical independence) and the p=2 rooted residual row bound. Then
```
||1_A ||F_w*Y_z||_HS||_2
 ≤ Cβ^-1/2 Σ_u (1+d(w,u))^-3 (1+d(z,u))^-5/2
 ≤ Cβ^-1/2 (1+d(w,z))^-3/2.
```
The last convolution bound is uniform in finite torus side N. For D=d(w,z)≥2, the two radius D/2 balls contribute at most C D·D^-5/2 and C D^3/2·D^-3 respectively, using 4D shell counting. In the rest within 2D of w the volume is O(D⁴) and both distances ≥D/2. In shells of radius r≥2D around w, the triangle inequality gives comparable distances to w and z; each dyadic shell contributes O(r^-3/2). At D<2 use convergence of the same dyadic sum with the +1 regularization. This calculation uses no comparison between the two trees.

Together on A:
```
||1_A ||E_w*(H⁻¹E_z−F_z)||_HS||_2
 ≤ C[β^-1/2 (1+d(w,z))^-3/2 + β^-11/20].                 (R101-a)
```
This is an improved comparison of the actual one-body inverse block after the native root-column color transport, not a transfer spectral-gap statement. To compare with R99's free crossing, apply V_z(w) to the row and V_z(z)^*=I to the column; the transported reference becomes H₀,wz^-1, and multiplying on the right by γ₅ recovers G=D^-1. The HS difference has precisely the bound (R101-a). The opposite block in the traced product is obtained by gamma-five Hermiticity in **this same z-rooted frame**; F_w was used only in the algebraic estimate, not as another reference in the crossing.

## 4. Consequence for original physical mass time laws (candidate)

Use unchanged R99 distinct-time signed-jet restoration, R96 uniform Var(q_r)≤Cβ^-11/10 for the positive representative, and R93 free decay. With D=1+d(w,z), the physical two-site connected source kernel differs from finite-m finite-AP free crossing by
```
C[β^-1/2 D^-9/2 + β^-11/20 D^-3 + β^-11/10] + sp.         (R101-b)
```
Indeed multiply (R101-a) by D^-3 for the linear block error, square (R101-a) for the quadratic error, use 2ab≤a²+b² and β^-1 D^-3≤β^-11/20 D^-3. The mark covariance uses Cauchy–Schwarz with the original complete mass-mark variance, not decorrelation across histories. At temporal midpoint d≥N/2 the error and free block imply C_N(N/2)=O(β^-11/10 + N^-6)+sp (the exponentially small linear term absorbed in the floor).

For g→0, require β^11/20 g³→∞ (equivalently β^11/10 g⁶→∞, or g≫β^-11/60). At t∼u/g divide (R101-b) by g⁶: the error is bounded by C[β^-1/2 g^-3/2+β^-11/20 g^-3+β^-11/10 g^-6], all tending to zero; for the first term use g≫β^-11/60. Finite mass removal/AP quadrature of R99 has block error O(β^-1+(1+t)/N), negligible after the same division and product estimate. Midpoint reversal and tilted-moment sharp recovery are unchanged. Hence the very same local coefficient 1/(480π⁴) holds in this enlarged window.

For R100's finite-support normalized packet at fixed moving momentum gK, let L=ceil(R/g) where R→∞ slowly and R³ M→0 with
```
M = β^-1/2 g^-3/2 + β^-11/20 g^-3.
```
M→0 under the enlarged window (e.g. R=M^-1/6). All bounds are polynomial in β before choosing R, and this choice has L≪N. Since d(w,z)≥t for the distinct-slice packet comparisons, multiplying (R101-b) by L³/g³ costs O(R³[M+M²]). The finite-m AP correction uses the unchanged R100 quadrature bound O(β^-1+(1+t+L)/N) per block, again negligible; midpoint after packet normalization is ≤C R³ M²+sp. The free Fejér/positive pair-profile, polarization and tilted reconstruction of frozen R100 blob `e8efe8f67691ecf02b312509097ddf03a8eb9405` propagate unchanged once this improved block comparison is independently accepted. In particular the candidate moving packet mass divided by g³ tends to (1−|K|)²(1+2|K|)/(16π²) for |K|≤1, zero otherwise.

The only new mechanism is reusing the same actual inverse via the independently endpoint-rooted extended column and exact spectral rewrite; no physical mass source is discarded. This remains logarithmic in a~N^-1, not g~a, no uniform full-volume Fourier comparison, tuned trajectory, D06/H3 closure, score or G edit. All new analytic estimates await independent review; exact symbolic checks of the balance and two-root matrix identity are supplementary, not a replacement.
