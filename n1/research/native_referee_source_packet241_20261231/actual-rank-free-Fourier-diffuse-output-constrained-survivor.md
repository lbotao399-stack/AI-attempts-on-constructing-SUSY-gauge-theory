# Actual rank-free Fourier suppression of a diffuse constrained output

This replaces the enlarged native rank and finite real axial plate pressure requirements of the single-survivor DPP receiver on the physically diffuse density class. It uses only the actual fixed four fundamental Fourier axial Hessian source and actual even-old local constrained inverse source previously used for dyadic row bounds. No coherent L/D split, native height count, co-location, local source insertion, or adaptive pressure mark. Still not a claim that a diffuse output survives arbitrary balanced saturated old rows.

Fix original positive m=aρ (a exponentially small compared with ρ), fixed actual complete even old read F_I≥0, actual compressed covariance K_I normal and Γ-Hermitian on its supported complement. C_I=mK_I Γ is Hermitian, ||C_I||≤1; C_I²=m² |K_I|². True same-law sources (fixed four fundamental physical Fourier phases U_μ=e^{2π ix_μ/L_phys}) give
E_m F_I≤P_N,
E_m[F_I Tr |K_I|²]≤P_N a^-4,
E_m[F_I Σ_μ ||[U_μ,K_I]||HS²]≤P_N/a².
All P_N used below, including fixed physical row and log factors, are residual-subpower; use fixed old mean bounded when available. U_μ commute Γ, hence for A=C_I²,
0≤A≤I, E_m F_I Tr A≤P_N a^-2ρ²,
E_m[F_I Σ ||[U_μ,A]||HS²]≤4m² E_m[F_I Σ ||[U_μ,K_I]||HS²]≤P_Nρ².
Here [U,A]=[U,C_I]C_I+C_I[U,C_I], so no functional calculus subtlety.

## 1. Uniform adaptive physical-density bound

For any actual adaptive unit w, write n_w(x)=||w(x)||² in the finite physical spin-color block. Assume ||n_w||_{ℓ^{4/3}(counting measure)}≤a B, with B deterministic. A site cap ||w(x)||≤a²B_0 suffices with B≤C B_0² on fixed physical volume (indeed interpolation with total density1 also improves this). Let M_w=ww†. Positive block Gram exact ||M_w(x,y)||HS=√(n_w(x)n_w(y)) and Tr M_w(x,x)=n_w(x).

As prior fixed-four spatial bound, d(x,y)=Σ_μ |U_μ(x)−U_μ(y)|², d≥c dist_phys². The deterministic periodic kernel k(x−y)=1/d(x,y) for x≠y, zero on diagonal, satisfies ||k||_{ℓ²}≤Ca^-2 sqrt(1+log1/a), by four-dimensional dyadic shells (fixed period). Young ℓ^{4/3}*ℓ²→ℓ⁴ and Hölder give exactly
Σ_{x≠y} n_w(x)n_w(y)/d(x,y)≤||n_w||_{4/3}² ||k||₂ ≤C B² sqrt(1+log1/a).
Thus offdiagonal absolute trace of M_w A bounded pointwise, UNIFORMLY over every such adaptive w, by
C B (1+log1/a)^{1/4} (Σ_μ ||[U_μ,A]||HS²)^{1/2}.
For diagonal, d_A(x)=Tr(P_x A), with 0≤d_A≤d_spin finite and Σ d_A=Tr A, so ||d_A||₄≤C (Tr A)^{1/4}. Therefore
<w,A w> ≤C a B (Tr A)^{1/4} + C B (1+log1/a)^{1/4}(Σ||[U_μ,A]||HS²)^{1/2}.
The RHS is independent of adaptive w. Take same-law F_I-weighted expectation of supremum, using Hölder with E F_I bound:
E_m[F_I sup_{||w||=1, ||n_w||4/3≤aB} ||C_Iw||²]
≤P_N B [a^{1/2} ρ^{1/2} + (1+log1/a)^{1/4}ρ]
≤P'_N Bρ.
A measurable supremum exists by finite-dimensional compactness (empty class =0); equivalently pointwise common bound avoids measurable selection. The diagonal is smaller because a/ρ→0. Log factors residual-subpower on original path.

For adaptive subspace D on which every unit vector has this density cap, same estimate pays ||C_I P_D||op², with no dimension factor. For B=ρ^-γ, genuine event bound loses exactly ρ^-γ (not B²). No plane rank, enlarged native rank or real finite profile pressure needed.

## 2. Bounded preimage survivor and necessary concentration

Suppose actual adaptive w unit and v with ||v||≤V, C_I v=w+e, ||e||≤1/4. Since C_I= C_I†,
||C_I w|| V≥ |<w,C_I v>|≥3/4.
By §1, weighted probability of existence of such actual w,v with density cap is ≤C P_N B V²ρ. For any fixed or residual-subpower V,B this is O(P'_Nρ). Even B V²≤ρ^-γ with γ<p is allowed for physical fractional max-height exponent p>0: original all-cell raw near-mass bound P_N F_I/ρ times ρ^p gives integrated contribution ≤P'_N ρ^{p−γ}. This controls every such eligible history, no native split or rank assumption. Equivalently outside weighted exceptional mass O(P_N B V²ρ), any unit bounded-preimage output must have density ℓ4/3>aB; this is a necessary concentration condition, NOT identification of a microscopic box or exclusion of concentrated hybridized range.

In particular any actual w∈E_{c≤Cm}∩ker T with density cap supplies bounded v=Γ(mK_m)^−1w, and exact C_Iv=w, as prior no-split source. Approximate native w, ||Tw||≤ε√a, gives e=−K T† A_old^-1 T w and true even-old adjugate E F_I||K T†A_old^-1||HS²≤P_Nβ/a implies bad weighted probability ≤P_N β ε². Choose ε=ρ^γ0 with 2γ0>1−p to pay original inverse residual cap. Remaining approximate survivor event paid by §1. The physical row/density cap is genuine; not inferred from native low height or old rank. Pure sign or chirality-resolved rank can supply survivor, but neither exact nor approximate mixed full saturation is automatic.

## 3. Scope

Only actual finite Fourier Hessian and same-old inverse source used. This is strictly stronger than prior no-split finite rank DPP for L4/3-density survivors. It does not establish that absence of a diffuse constrained output implies microscopic localization, nor does it control arbitrary independently masked f E_c on a hybrid edge. Genuine fully saturated diffuse old directions and concentrated constrained range remain. No raw score claim.
