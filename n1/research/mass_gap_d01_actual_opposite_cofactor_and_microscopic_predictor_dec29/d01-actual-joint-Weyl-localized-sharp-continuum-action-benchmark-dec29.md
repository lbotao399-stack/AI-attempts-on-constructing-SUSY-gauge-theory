# Joint localized positive Weyl low directions: sharp continuum action benchmark and actual overlap intertwiner

Conditional source benchmark requested; not a physical probability or score. Uses real SU(2) basis T_a^fund=i sigma_a/2 (so -Tr(T_a²)/2=1/4, original Short distance convention), standard adjoint spin1 Hermitian generators (J_a)_{bc}=-i epsilon_{abc} up to harmless common sign, Euclidean Clifford. Curvature squared below is sum over mu<nu and adjoint a of |F^a_mu nu|², not trace norm or doubled index sum. Actual Wilson deficit s(U)=1−Tr U/2, coefficient β, original Running slope 3/pi² log(1/a). No silent change physical normalization.

## 1. Exact spin1-Weyl coupling upper bound

Use selfdual t'Hooft symbols eta^j, normalized Σ_{mu<nu} eta^i_mu nu eta^j_mu nu=2δ_ij (and opposite duality orthogonal). Write F^+_mu nu=Σ_j eta^j_mu nu B_j^a. Then ||F^+||²=2||B||_Frob². On a chiral two-component spinor the curvature matrix term in Weitzenböck identity is, up to overall sign and interchange dualities, 2 Σ_{j,a} B_ja sigma_j ⊗ J_a. Indeed D² commutator sums μ<ν once, Clifford contracted generators on that chirality i eta^j sigma_j, gauge generators iJ_a. This is standard Hermitian Euclidean Lichnerowicz convention D†D=−∇²+curvature; sign irrelevant to lower bound.

Claim ||Σ B_ja sigma_j⊗J_a||op≤sqrt(3/2)||B||_Frob. For a unit vector ψ in C²⊗C³ take Schmidt decomposition in spin factor (rotate Pauli coordinate axes, Euclidean norm invariant):
   ψ=√λ |↑>⊗u + √(1−λ)|↓>⊗v,
with u,v orthonormal complex color vectors (rank-one case λ=0 or1 trivial). Let A_a=u†J_a u, B'_a=v†J_a v, Z_a=u†J_a v. Matrix M_{ja}=ψ†sigma_j J_a ψ real. Its z row λ A−(1−λ)B'; sum squared norm of x and y rows =4λ(1−λ) Σ|Z_a|². For cross product representation A=−i ubar×u, B'=−i vbar×v, Z=−i ubar×v, vector identity (a×b)·(c×d)=(a·c)(b·d)−(a·d)(b·c), with bilinear dot and Hermitian norm distinct, gives
    |A|²=1−|u^T u|², |B'|²=1−|v^T v|²,
    A·B'=−|u^T v|²  (u†v=0),
    Σ|Z|²=1−|u^T v|².
Hence
   ||M||²=1+2λ(1−λ)−λ²|u^Tu|²−(1−λ)²|v^Tv|²−2λ(1−λ)|u^Tv|²≤3/2.
Cauchy on real B against M gives claimed Hermitian operator norm. Consequently actual continuum chiral curvature matrix bounded by sqrt3 |F^±| (since 2 sqrt(3/2)/sqrt2=sqrt3). No assumption F selfdual globally; one respective duality per chirality.

## 2. Sharp Sobolev, refined Kato, compact approximate Weyl zero

In R⁴ on real compact scalar g the classical sharp Sobolev (Aubin–Talenti) inequality is
    ||∇g||²₂ ≥ (8π/√6) ||g||₄² .
Constant checked with bubble g=(1+r²)^−1: ∫g⁴=π²/6, ∫|∇g|²=4π²/3; approximation by cutoff yields same sharp value. Standard sharp Sobolev theorem is the only external analytic inequality invoked here; no sharp DISCRETE covariant version presumed. Apply to g=|ψ| for smooth compact supported adjoint Weyl ψ on flat local lifted patch.

Refined Kato near zero derived directly: at each x, Dirac contraction C maps four covariant derivatives v=(∇_μψ) to same opposite-chirality spinor; CC†=4I by Clifford. Orthogonal split v=v0+C†(Dψ)/4, Cv0=0, ||v−v0||=|Dψ|/2. Choose spatial orthogonal axes so derivative ∇|ψ| along axis 1 (at zero use standard Lipschitz approximation). For v0, gamma1 times component1 is negative sum of other three gamma terms, so ||(v0)_1||²≤3 Σ_{j>1}||(v0)_j||² and ≤(3/4)||v0||². By Cauchy derivative of norm ≤|v_1|; then for every epsilon>0
    ||∇|ψ|||₂² ≤(3/4+epsilon)||∇ψ||₂²+C_epsilon||Dψ||₂² .
This uses actual unitary connection and Euclidean gamma; no holonomy approximation. For exact harmonic ψ epsilon removable.

Weitzenböck with §1 pointwise curvature norm, Hölder:
    ||∇ψ||₂² ≤||Dψ||₂² + sqrt3 ||F^±||_{2,supp} ||ψ||₄² .
So
    (8π/√6)||ψ||₄² ≤(3/4+epsilon) sqrt3 ||F^±||₂ ||ψ||₄² + C'_epsilon ||Dψ||₂² .
If ψ supported in ball B_R with ||ψ||₂>0, Hölder ||ψ||₄²≥vol(B_R)^−1/2 ||ψ||₂²=c R^-2 ||ψ||₂². For any sequence of such approximate zeros with R||Dψ||₂/||ψ||₂→0, take fixed epsilon and then epsilon↓0:
    liminf ||F^±||²_{2,B_R} ≥ [(8π/√6)/((3/4)sqrt3)]² =512π²/81.
For two approximate zeros of opposite chirality supported in same B_R, each proof on its own duality, sum independent:
    liminf ||F||²_{2,B_R} ≥1024π²/81.                         (A)
No topological charge or index assumption, actual local sufficient approximate-zero property. The inequality is a necessary energy cost, not existence of modes at equality.

## 3. Original Wilson coefficient and comparison to counting/actual reserve

For smooth field plaquette U_p=exp(a² Σ_a F^a T_a+o(a²)), Wilson deficit s(U_p)=1−TrU_p/2=1−cos(a²|F|/2)+o(a⁴)=a⁴|F|²/8+o(a⁴). Thus under **sharp actual lattice-to-continuum action and approximate-mode convergence** on this region, βΣ s(U_p)≥β(128π²/81−o(1)) by (A). With actual original asymptotic β/log(1/a)→3/π², ideal full action exponential power is 128/27≈4.74074; one chirality alone 64/27≈2.37037. This is above a^-4 count for one common ball center ONLY if full action exponent could be reserved with same source and no other costs. It is not a probability estimate: actual bare gauge density includes denominator, Pfaffian/history/marks, and background typical energy.

Existing actual strong-flag source packet11 Startup 71c4234fcddd2237c65bbe7ace0651e1700e4e4d required FAILED plaquette r_p>t and residual price r_p²/2−b_f t r_p≥3r_p²/8, with r_p²=2s. Source packet11 splits this in half to retain threshold/other costs, giving at best (3/16) Re z r_p² plus further actual constants. Relative to full β s, this is (3/8)(Re z/β)≤not automatically even a fixed sharp fraction; at Re z=β ideal would be only 48/27≈1.778, below center count4, and lower actual rate may cost more. A smooth concentrated continuum field can have every microscopic plaquette below the hard threshold, so its action is not the existing failed-group reserve at all. The actual prior aggregate innovation exponential also does not pay coherent mean F. Do not convert (A) to actual strong-mark rarity.

## 4. Actual lattice positive height intertwiner really transfers strong localization on moderate heights

Exact original half-overlap D normal, GW circle D+D†=2D†D, gamma-hermitian; on positive true height E_c, K=D^-1−1 is anti-Hermitian, anticommutes Γ and K†K=k_c²I, k_c=sqrt(1−c²)/c. Therefore polar J_c=K/k_c unitary map plus→minus (c∈(0,1)), and
    D=(1+K)^−1=c²(1−K),     D_{−+}u=−c sqrt(1−c²) J_c u
for u in E_c plus. This is exact actual same native height, including degeneracy (not kernel). For normalized u plus localized in physical ball B_R with tail ||1_{B_R^c}u||≤τ, actual original exponential locality and Schur at enlarged ball B_{R+ell a} give
    ||1_{B_{R+ell a}^c} J_c u|| ≤ [C e^{-m ell}+C τ]/[c sqrt(1−c²)].          (B)
Because D_{−+} acting on inner part crosses ≥ell microscopic cells, and operator norm on tail bounded. If c≥a^P, c≤1/2, τ≤a^{P+eta}, and ell≥(P+eta)log(1/a)/m, RHS O(a^eta). For R≫a log(1/a) genuine shared physical ball with both chirality directions. More generally on true band E_[c_lo,c_hi] plus, D_{−+} maps opposite native band and has norm lower c_lo sqrt(1−c_hi²), so normalizing D_{−+}u gives analogous tail with c_lo. It is not necessarily one eigenvector but whole opposite band approximate zero height≤c_hi. This exact transfer works before any observer, no mass source probability.

Existing packet54 low vector curvature obstruction assumes only τ small fixed, not relative to c; packet60 localization complement may mix arbitrary heights including kernel and has only union-of-cells support, need not true invariant native band. Packet56 already assumes both full sign spaces power-localized (possibly different site cores) and pays opposite residual algebraically, not occurrence. None directly establishes the **same-ball one native/bounded-below band localization with tail o(c)** of (B) on uncovered jointly missed event. For ultrasoft c smaller than every fixed power, 1/c destroys tail transfer unless stronger actual estimates; exact kernel positive-chiral partner does not exist. Do not infer both localization from arbitrary concentrated E vector.

## 5. Remaining sharp lattice transfer

Original packet54 L_cov≤14 D†D+W_* plus discrete nonsharp Sobolev gives threshold epsilon_1>0 only. It is not lattice Weitzenböck with sharp duality matrix or sharp refined Kato. To import (A) on actual original low modes, need localized lifted interpolation with near-continuum derivative D and both covariance/curvature actions controlled with asymptotically sharp constants, actual weak chart and buffer so cut errors Rc/R-scale vanish. Rough plaquettes and local gauge torons need separate actual source; weak max curvature alone does not guarantee sharp interpolation of low mode. Neither current low inverse weighted donor nor actual B comparison supplies it. Thus park sharp threshold as source benchmark and exact moderate-height partner lemma, not proof of rare event or score.

Independent peer requested for constants and actual partner scope.
