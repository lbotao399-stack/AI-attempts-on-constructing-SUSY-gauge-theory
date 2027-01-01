# Fixed-four-phase spatial kernel estimate pays all native near-mass cells on diffuse class, no enlarged rank

Improves prior B7-accepted Fourier-average dyadic constrained shell proof. Uses only four fundamental physical Fourier phase commutators and true even-old local inverse source. No enlarged native rank assumption, no adaptive spectral mass marker, no exchange of independent heights.

Fix actual even complete old roster I, positive F_I, true constrained normal K_I, norm≤1/m. Exact actual positive Fourier axial source yields for each fixed nonzero fundamental coordinate multiplier U_μ(x)=exp(2π i x_μ/L_phys), μ=1..4:
 E_m[F_I ||[U_μ,K_I]||HS²] ≤P_N/a².
This is a bound on NORM SQUARED, weighted RMS ≤P_N^1/2/a. True local constrained inverse source gives E_m[F_I Tr(P_x|K_I|²)]≤P_N, hence full trace ≤P_N V, V~a^-4 at fixed physical period. Fixed old mean E F_I≤C_I. All on original normalized same law.

Let P_U=Σ_{native c≤Cm} E_c, actual near-mass whole projector. Restrict to class ℭ where ∥P_U e_x∥≤a² B_N for every actual physical coordinate, B_N residual-subpower. This is the ONLY low rank/visibility assumption. It immediately implies rank P_U=Σ_x Tr(P_x P_U)≤C V a⁴ B_N²≤C B_N² (fixed spin/color count); no rank assumption on enlarged native c≤a or constrained shell ranks. Other non-diffuse classes remain separate. Literal smooth actual external rows f,g have norm≤P_N√a. Put f_c=f E_c, g_d=E_d g, both actual independent height masks kept. Then positive M_f=Σ_{c∈U} f_c† f_c has diagonal site trace
 Tr M_f(x,x)=Σ_c ||f_c(x)||²≤Σ_c ||f_c||² ||E_c P_x||HS²≤P_N a·a⁴ B_N²≤P_N' a⁵.
Similarly M_g=Σ_d g_d g_d†. Positivity implies ||M_f(x,y)||HS≤sqrt(Tr M_f(x,x) Tr M_f(y,y))≤P_N' a⁵, exact block Gram Cauchy. No arbitrary spatial adaptive row input.

## 1. Spatial Hilbert-Schmidt estimate, integrable inverse-distance weight in four dimensions
For λ≥1 let W_λ=φ(a |K_I|/λ), fixed Lipschitz φ in [0,1], zero for s≤1/2, one for s≥1. It commutes K_I, NOT assumed commute E_c. Let A=W_λ² positive. Normality and entrywise spectral commutator for scalar Lipschitz cutoff yield
 ||[U_μ,A]||HS²≤C (a/λ)² ||[U_μ,K_I]||HS²,
so weighted expectation ≤P_N λ^-2. Also A≤C (a/λ)² |K_I|² pointwise spectral order. Thus
 E_m[F_I Tr A]≤P_N (a/λ)² V.

Set deterministic w(x,y)=Σ_μ |U_μ(x)−U_μ(y)|². On fixed periodic physical four-torus, w≥c dist_phys(x,y)² for shortest coordinate periodic distance, with period constants. For x≠y, actual lattice sum Σ_{y≠x} 1/w(x,y)≤C a^-4: dyadic shells radius R≥a contain ≤C(R/a)^4 sites, each contribution ≤R^-2, sum ≤C a^-4∑R²≤C a^-4. Thus total Σ_{x≠y}1/w≤CV². Exact aligned spin/color coordinate kernels, AP signs harmless for diagonal multipliers.

Now Σ_c ||f_c W_λ||²=Tr(M_f A). Split diagonal and off-diagonal before absolute estimates. On ℭ, diagonal weighted expectation≤P_N a⁵ E_m F_I Tr A≤P_N a³/λ². Offdiagonal pointwise absolute:
 |Σ_{x≠y}Tr M_f(x,y) A(y,x)|≤[Σ ||M_f(x,y)||HS²/w]^{1/2}[Σ w ||A(y,x)||HS²]^{1/2}
 ≤P_N a [Σ_μ ||[U_μ,A]||HS²]^{1/2}
since a^10 V²≈a². Same-law weighted Cauchy with E_m F_I≤C_I gives expected offdiag ≤P_N a/λ. Therefore
 E_m[F_I 1_ℭ Σ_c ||f E_c W_λ||²]≤P_N a/λ
and identical for g. This is weaker per shell than rank-Fourier gain λ^-4/3 but eliminates ALL enlarged rank assumptions. No rank of W_λ used. No phase multiplier must depend on actual gauge.

## 2. Exact native independent cells via constrained dyadic shells
Split K_I by true OWN normal singular projections J_low=1_{a|K_I|<1} and J_λ=1_[λ,2λ)(a|K_I|), λ=1,2,4,... up to a||K_I||≤1/ρ. J_λ≤W_λ², commutes K_I. Each literal native cell
 |f E_c K_I J_λ E_d g| ≤(2λ/a)||f E_c W_λ||||W_λ E_d g||.
Native and constrained masks never interchanged. Sum c,d by Cauchy on actual finite native labels, number heights n_U≤rank P_U≤P_N' on ℭ:
 Σ_{c,d}|...|≤(2λ/a)n_U sqrt[(Σ_c||fE_c W_λ||²)(Σ_d||W_λ E_dg||²)].
Multiply F_I 1_ℭ, same-law weighted Cauchy and §1 yields ≤P_N per shell. Low J_low operator norm≤1/a gives ≤P_N by same native orthogonality. Number shells ≤C(1+logρ^-1), which is residual-subpower (retain explicitly if desired). Thus true independent-height absolute sum on ℭ is bounded by P_N(1+logρ^-1), with no inverse residual power: not a coherent sum and no top-top exclusion. Multiply actual native max-height fractional weight min(1,max(c,d)/a)^p≤Cρ^p for c,d≤Cm. For every fixed p>0,
 E_m[F_I 1_ℭ Σ_{c,d≤Cm} weight·|fE_c K_I E_dg|]≤P_N(1+logρ^-1)ρ^p→0.
All fixed even old I, including top-top, near exact zero optionally included; nonempty I finite fixed original rows. No assumption finite/slow native rank outside actual near-mass diffuse class. The diffuse class itself implies slow rank as above. Non-diffuse/partially localized modes not automatically covered, and F_I=0 ignored by weighted zero. No full U1 score.

## 3. Coherent spatial inverse consequence (separate, no independent masks)
The same fixed phase commutators give E_m[F_I Σ_{dist_phys≥δ}||(K_I)_{xy}||HS²]≤P_N/(a²δ²), genuine same-law spatial tail for fixed δ>0. For literal spatially separated rows f,g with smooth deterministic θ=0 on supp f and 1 on supp g, if its Fourier ℓ¹ weighted by (1+|k|) finite and actual phase estimates through residual Fourier range with a sufficiently rapidly decaying tail (or use separated-region weight directly), weighted HS norm SQUARED of [θ,K_I]≤P_N/a², weighted RMS≤P_N/a. Since ||f||||g||≤P_N a and f K_I g equals ± f[θ,K_I]g, E_m F_I |fK_I g|≤P_N, no ρ^-1. Alternatively direct Cauchy on separated-region kernel gives same without Fourier tail. This is coherent separated row bound only, not independent native masks (the preceding dyadic diffuse proof supplies those separately).
