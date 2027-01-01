# Actual four-phase dyadic independent-height bound with L^{4/3} native projector density (no pointwise diffuse cap)

Strict relaxation of U13 exact old-weighted fixed-four-phase proof, retaining same old local constrained inverse trace and actual physical axial commutator. Covers mixed spikes with sufficiently small integrated low projector density; no enlarged native rank assumption. No inference this density condition holds on every low class.

Fix actual native near-mass whole P_U=Σ_{c≤Cm}E_c. On actual class ℭ assume site scalar density n(x)=Tr(P_x P_U) satisfies
 ||n||_{ℓ^{4/3}(bare sites)}≤a B_N,
with B_N residual-subpower (e.g. polynomial N; actual fixed physical period). This is physical L^{4/3} density bound if continuum n/a⁴ used. It follows from prior pointwise diffuse cap or actual ℓ² IPR density bound, but is strictly weaker. It allows certain small localized spikes. Rank P_U=Σ_x n(x)≤V^{1/4}||n||_{4/3}≤C B_N, so near-mass finite/slow rank follows automatically; no enlarged-band rank. 

Actual physical fixed rows f,g satisfy ∥f∥,∥g∥≤P_N√a (true refined wave subpower). Keep native masks f_c=f E_c and g_d=E_d g. Define positive M_f=Σ_c f_c† f_c. Its site diagonal d_f(x)=Tr M_f(x,x)≤||f||² n(x)≤P_N a n(x), using ∑c orthogonal and P_U evaluation; similarly M_g. Positive block Gram gives ||M_f(x,y)||HS²≤d_f(x)d_f(y)≤P_N a² n(x)n(y).

## 1. Four fundamental actual Fourier phases and discrete convolution

For true constrained normal K_I, fixed even paired F_I, actual phase source gives E_m[F_I||[U_μ,K_I]||HS²]≤P_N/a² (μ=1..4), and true even-old constrained local source gives E_m[F_I Tr|K_I|²]≤P_N V. Define W_λ=φ(a|K_I|/λ), fixed Lipschitz 0≤φ≤1, zero below1/2, one at≥1, A=W_λ². Then 0≤A≤I, A≤C(a/λ)²|K_I|², normal entrywise Lipschitz bound E_m[F_I||[U_μ,A]||HS²]≤P_N λ^-2. Thus E_m F_I Tr A≤P_N a^-2/λ². λ≥1 and λ≤1/ρ as actual dyadic shell.

Let w(x,y)=Σ_μ |U_μ(x)−U_μ(y)|² on actual periodic physical four-torus, comparable shortest distance². Define discrete translation-invariant k(z)=1/w(z,0) for z≠0, k(0)=0. Actual dyadic lattice count in four dimensions gives
 ||k||_{ℓ²}²≤C a^-4(1+log a^-1),
because at radius R≥a, #O((R/a)^4) ×R^-4=O(a^-4) per dyadic shell. Hence discrete Young convolution (counting measure, exponents 4/3,2,4) gives
 Σ_{x≠y} n(x)n(y)/w(x,y) =〈n,k*n〉≤||n||_{4/3}² ||k||₂≤C B_N² sqrt(1+log a^-1).
This is critical discrete logarithm, not an assumption of continuum integrability at lattice diagonal.

## 2. Weighted row bound via diagonal interpolation and offdiagonal Cauchy

Exact Σ_c ||fE_c W_λ||²=Tr(M_f A). For offdiagonal use block HS Cauchy with w:
 |Σ_{x≠y}Tr M_f(x,y)A(y,x)|
 ≤ [Σ ||M_f(x,y)||HS²/w]^{1/2} [Σ w||A(y,x)||HS²]^{1/2}
 ≤a P_N B_N (1+log a^-1)^{1/4} [Σ_μ||[U_μ,A]||HS²]^{1/2}.
Weighted expectation on same original F_I 1_ℭ by Cauchy, E F_I≤C_I, ≤a P_N'/λ.

For diagonal d_A(x)=Tr A(x,x), physical finite coordinate multiplicity d_*=12, 0≤d_A≤d_*. Thus ||d_A||_{ℓ⁴}≤C(Tr A)^1/4. Positive block trace bound:
 Σ_x Tr(M_f(x,x)A(x,x))≤P_N a ||n||_{4/3} ||d_A||₄≤P_N a² B_N (Tr A)^1/4.
On actual F_I weighted law use Hölder (not independent factors):
 E[F_I(Tr A)^1/4]≤(E F_I)^3/4 (E F_I Tr A)^1/4≤P_N a^-1/2 λ^-1/2.
Hence diagonal ≤P_N' a^{3/2} λ^-1/2≤P_N' a/λ since aλ≤a/ρ→0. Combined
 E_m[F_I 1_ℭ Σ_c||f E_c W_λ||²]≤P_N' a/λ,
same g. All subpower rank/density/wave/log factors explicit in P_N'; no pointwise native row cap after height needed. The mild L^{4/3} density class controls offdiag Coulomb and diagonal through true old local trace.

## 3. Actual independent-height dyadic shells and scope

As U13 accepted original proof, split K_I by own singular J_λ (λ=1,2,4,...≤1/ρ) and J_low<1/a. J_λ≤W_λ², commutes K_I but not native E_c; literal cells
 |fE_c K_I J_λ E_dg| ≤ (2λ/a)||fE_c W_λ|| ||W_λ E_dg||.
Sum actual native whole height labels using ordinary Cauchy count≤rankP_U≤C B_N, weighted Cauchy same law and row estimate gives each shell ≤subpower constant. Low shell same by orthogonal native sum and norm 1/a. O(logρ^-1) shells residual-subpower. Multiply actual native physical max-height fractional b^p≤Cρ^p, any p>0:
 E_m[F_I 1_ℭ Σ_{c,d≤Cm} weight |fE_c K_I E_dg|] ≤P_N'(1+logρ^-1)ρ^p→0.
This pays old top-top and all near-mass independent cells on density class ℭ, no enlarged rank/gap/diffuse pointwise assumption. Mixed modes violating L^{4/3} projector density (e.g. substantial microscopic spikes) and actual coverage remain. Adaptive box-fusion strong-localization source covers some such classes separately. No arbitrary low rank inference, no score.
