# Actual rank-free constrained low box frame from four Fourier phases

This is an occurrence/geometry consequence of the previously peer-accepted original weighted fixed-even-old axial phase source, not a donor of sharp native old-height dephasing variance. The constrained operator is C = C_I = m K_I Γ, Hermitian, with ||C|| ≤ 1. Its actual four fundamental physical coordinate phase commutators satisfy
E_m [F_I Σ_{μ=1}^4 ||[U_μ,C]||_HS²] ≤ P_N ρ²,
on the same original physical law, fixed literal old retained read F_I ≥ 0. Fixed physical periods are bounded. The scalar symbol U_μ(x)=exp(2π i x_μ / period_μ) on the fine sites is unrelated to gauge-link notation. All norms here are actual fine Hilbert norms, with spin/color finite.

## 1. One common deterministic box-frame error, no rank or spatial union

Let ℓ lie between a and a fixed fraction of the physical period. On a deterministic periodic grid of spacing comparable to ℓ take nonnegative Lipschitz functions χ_j supported on physical boxes B_j of side Cℓ, with bounded overlap, Σ_j χ_j²=1 pointwise, |∇χ_j|≤C/ℓ. For example normalize translates of one fixed compact bump by their positive square-sum. On the fine sites, periodic shortest coordinate distance d_phys gives
Σ_j |χ_j(x)−χ_j(y)|² ≤ C min(1,d_phys(x,y)²/ℓ²)
≤ C ℓ^-2 Σ_μ |U_μ(x)−U_μ(y)|².
Indeed for nearby x,y only a fixed number of bumps are nonzero at either endpoint, and for distant endpoints sum-square ≤4. Fundamental phase chord is comparable to shortest periodic coordinate difference at fixed period.

Define Q_ℓ=Σ_j ||[χ_j,C]||_HS². The exact kernel expression and pointwise preceding bound yield
E_m F_I Q_ℓ ≤ P_N ρ² ℓ^-2.
This is one deterministic nonnegative scalar on each actual gauge field, with no probability union over grid boxes or adaptive spectral vectors. Put C_loc=Σ_j χ_j C χ_j. Its kernel vanishes unless endpoints share a box; from C−C_loc=½ Σ_j [χ_j,[χ_j,C]], the coefficient 1−Σχ_j(x)χ_j(y)=½ Σ|χ_j(x)−χ_j(y)|² lies in [0,2]. Hence ||C−C_loc||_HS² ≤ C Q_ℓ. Thus the constrained operator is genuinely close in weighted HS (and op) to physical-range O(ℓ), though not necessarily block diagonal.

## 2. Actual all-rank localized redundant frame with exact broad spectral range

For any α∈(0,1], possibly adaptive, let R=1_{|C|≥α}, R'=1_{|C|≥α/2}; no gap or rank assumption. In a spectral basis of C the matrix entries of (1−R')χ_j R have |λ_out−λ_in|≥α/2. Consequently
Σ_j ||(1−R')χ_j R||_HS² ≤ 4 Q_ℓ/α².
This also holds uniformly for any subprojection of R on the right. Set J_j=R'χ_jR. Then J_j maps R into the true broad constrained spectral subspace R', and
R−Σ_j J_j†J_j = Σ_j R χ_j (1−R')χ_j R ≥0,
with trace ≤4Q_ℓ/α². Also, writing P_{B_j} for literal spatial site mask,
Σ_j ||(1−P_{B_j})J_j||_HS² ≤ Σ_j ||(1−R')χ_jR||_HS² ≤4Q_ℓ/α²,
because (1−P_{B_j})χ_j=0. Thus the frame is nearly Parseval on the ENTIRE R (absolute total trace loss, not loss divided by rank), and its columns are localized in the box of their deterministic label, with summed squared leakage controlled by the same scalar. No rank entropy, no sphere net, no adapted geometric fit. For Q_ℓ≤α² ε²/4 the frame operator lies in [(1−ε²)R,R], and replacing J_j by J_j(Σ J†J)^{-1/2} on R gives exact Parseval frame, total leakage²≤ε²/(1−ε²).

The weighted exceptional mass is
E_m F_I 1_{4Q_ℓ/α²>ε²} ≤ P_N ρ²/(ℓ² α² ε²).
For ℓ=ρ^δ, α=ρ^γ, ε=ρ^ζ with δ+γ+ζ<1, this beats any fixed residual factor within that exponent margin (assuming actual P_N is residual-subpower, as in the original four-phase source). These boxes are genuinely deterministic physical cubes of residual-shrinking size, unlike arbitrary adaptive sparse support. The J_j are NOT orthogonal in target, and R' is constrained C_I spectrum, not native D heights.

## 3. Exact limitation for remaining old D

For any unit exact C-eigenvector ψ with |λ|≥α, the packet χ_jψ satisfies Σ_j ||(C−λ)χ_jψ||²≤Q_ℓ and Σ_j||χ_jψ||²=1. The preceding frame is its broad true-spectral repair without a sharp spectral gap. It does not yield true native eigenvector boxes after fixed old finite-rank update; the native near-tied old-height variance may change discontinuously under arbitrarily small operator perturbation. The achieved box radius and total leakage are residual powers, not physical powers a^{1+η}. In particular this does NOT imply the hypotheses of B7 all-subcritical-box finite-codimension local-pulse Remez (raw volume a^-b, 0<b<2, strong physical leakage and coherent localized/diffuse native split). The exact genuine geometry improvement is a localized redundant FRAME of the whole constrained output spectrum, independent of rank and without spatial entropy. Converting it to a native sharp-height splitting or a large-physical-box conditional gauge likelihood remains unsupplied.