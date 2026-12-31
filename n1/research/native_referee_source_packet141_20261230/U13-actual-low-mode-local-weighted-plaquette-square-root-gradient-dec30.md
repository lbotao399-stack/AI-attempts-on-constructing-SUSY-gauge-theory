# Actual low-mode covariant gradient bound by LOCAL mode-weighted plaquette defect

Frozen 2026-12-30 23:50 UTC. Genuine deterministic local weighted alternative to global near-flat admissibility. Same mass-one donor Wilson X and all four AP seam signs, original actual admitted bare gauge weight (gauge_weight.md §1, fundamental cap<1/120, adjoint cap≤1/60, native gap H_W²=X†X≥1/2, ||X||≤13). No global ε_N→0 assumed. This is a bare spectral-vector estimate, not a source-law average nor all-depth observer lower.

Let T_μ be actual unitary adjoint signed lattice shifts; C_μ=(T_μ+T_μ†)/2, S_μ=(T_μ−T_μ†)/2, W_μ=1−C_μ=(1−T_μ)†(1−T_μ)/2≥0, W=ΣW_μ, Q=Σγ_μ S_μ. Then X=W−1+Q, Q anti-Hermitian, Re X=W−1. The spin γ matrices unitary Hermitian Clifford commute with shifts. Direct expansion
 X†X=1+Σ_{μ<ν}(W_μW_ν+W_νW_μ)−Σ_{μ<ν}γ_μγ_ν[S_μ,S_ν]+[W,Q],
using −S_μ²=2W_μ−W_μ². For U_μ=1−T_μ,
 4 Re⟨ψ,W_μ W_ν ψ⟩
  = Re⟨U_μψ,U_μ U_ν† U_ν ψ⟩
  = ||U_ν U_μ ψ||²
    +Re⟨U_μψ,([U_μ,U_ν†]U_ν+U_ν†[U_μ,U_ν])ψ⟩.
Every cross-direction commutator is finite sum of shifts times multiplication by actual plaquette transporter difference, with local norm ≤actual adjoint plaquette chord. AP signs cancel on each plaquette exactly. Expand the remaining factors into finite shift words of bounded length (≤fixed constant), with unitary parallel transports. Each error quadratic form is bounded in absolute value by CΣ_p r_p Σ_{x within fixed radius R0 of p}||ψ(x)||², using 2ab≤a²+b² at its actual translated endpoints, r_p=||1−Ad U_p||. Define V_U positive diagonal potential v_U(x)=Σ_{p:d(x,p)≤R0}r_p. It is uniformly bounded (finitely many plaquettes per site). Dropping the positive ||U_ν U_μ ψ||² terms yields EXACT quadratic form
             A=X†X ≥ I−C V_U.
This is the local version of the native gap algebra, not replacement by global max r_p. No smallness of V_U needed.

To pass to square root without INVALID monotonicity of positive part, let B=C V_U (nonnegative diagonal), so A+B≥I and actual admissible A≥γI with γ=1/2. The exact positive operator identity
   sqrt(A+B)−sqrt A = (1/π) ∫_0^1 du ∫_0^∞ t^{1/2} R_{u,t} B R_{u,t} dt,
   R_{u,t}=(A+uB+tI)^{-1}
follows by differentiating the scalar resolvent-integral functional calculus for the square root (finite dim, uniform gap). Each A+uB is finite-range ≤2 with uniform upper norm Λ independent volume and u, and gap≥γ. The elementary geometric resolvent expansion (Λ+t)^-1 Σ_n [I−(A+uB+t)/(Λ+t)]^n has n-th term range2n and contraction ≤q_0^n with q_0=1−γ/Λ<1 (using q_t=(Λ−γ)/(Λ+t)≤q_0). Summing only n≥d(x,y)/2 gives
  ||R_{u,t}(x,y)|| ≤ C/(γ+t) exp(−κ d(x,y))
uniformly on actual periodic graph, fixed spin/color. The exponential row sum finite independent period by polynomial ball count. Weighted Cauchy yields
 ||B^(1/2) R ψ||² ≤ C/(γ+t)² Σ_y (Σ_x e^{−κ d(x,y)} v_U(x)) ||ψ(y)||².
Integrate t^{1/2}/(γ+t)^2 (finite) and u. Since sqrt(A+B)≥I, obtain genuine local square-root lower in quadratic forms
     sqrt A ≥ I−C \widetilde V_U,
     \widetilde v_U(y)=Σ_x e^{−κ d(x,y)} v_U(x).
This uses the admitted fixed positive gap, not any near-one global cap beyond original physical support.

Polar V=X A^{-1/2}, D=(I+V)/2 normal. For any ψ,
 Re⟨ψ,Xψ⟩=Re⟨V†ψ,sqrt A ψ⟩
 =−⟨ψ,sqrt A ψ⟩ + 2Re⟨D†ψ,sqrt A ψ⟩.
Actual ||sqrt A||≤13 and ||D†ψ||=||Dψ||. Using above lower and Re X=W−I yields
     Σ_μ ||(1−T_μ)ψ||² = 2⟨ψ,Wψ⟩
          ≤ C⟨ψ,\widetilde V_U ψ⟩+52||Dψ||||ψ||.
For any normalized vector in actual spectral subspace c≤b, last term ≤52b. For a fixed rank/chirality actual bare projection E, trace over any orthonormal basis yields
    Tr(E W E) ≤ C Tr(E \widetilde V_U E)+26 b rank E.
Thus the relevant deterministic donor is the true **mode-weighted exponentially local plaquette defect**, not global collar max. At exact zero same bound with b=0. This is compatible with actual nontrivial topology; no global gauge trivialization. Does not infer that the mode-weighted defect is small under original positive retained law (adaptive low projector can concentrate), nor replace true slot covariance by local Laplacian. This exact local inequality can feed genuine short-prefix/block averaged Gram estimate with additional actual path deformation/rare stencil data; long physical observer still needs all-depth kinetic renewal. No score.

## Squared low-height improvement from same local expansion (joint B7 suggestion, 23:56 UTC)

For actual A=X†X, its exact expansion A−I used above is a sum of bounded W_μ W_ν terms and finitely many local shift-commutator errors. Since 0≤W_ν≤2, ||W_ν ψ||²≤2⟨ψ,W_νψ⟩; multiply by bounded W_μ and sum finite terms gives squared norm contribution ≤C calE(ψ), calE=Σ||(1−T_μ)ψ||². For commutator errors each actual finite shift-diagonal term has squared norm bounded by local weighted r_p² ||ψ||², where r_p≤2 (indeed original collar small), so ≤C⟨ψ,V_Uψ⟩. Hence
    ||(A−I)ψ||²≤C(calE(ψ)+⟨ψ,V_Uψ⟩).
By commute of functions of A,
    ||(sqrt A−I)ψ||≤||(sqrt A+I)^−1|| ||(A−I)ψ||
                    ≤C sqrt(calE+⟨V_U⟩).
In the polar estimate split the cross:
 2 Re⟨D†ψ,sqrt A ψ⟩ =2 Re⟨D†ψ,ψ⟩+2 Re⟨D†ψ,(sqrt A−I)ψ⟩
                     =2||Dψ||²+cross,
using true half-overlap Re D=D†D (normal). Multiply original W form by 2 to obtain
   calE ≤ C⟨ψ,Ṽ_Uψ⟩+4||Dψ||²+C||Dψ|| sqrt(calE+⟨ψ,V_Uψ⟩).
Since Ṽ≥V (includes diagonal x=y), Young absorbs 1/2 calE and bounds remaining by C||Dψ||²+C⟨Ṽ⟩. Thus sharpened exact local quadratic form
       Σ_μ||(1−T_μ)ψ||² ≤ C⟨ψ,Ṽ_Uψ⟩+C||Dψ||².
For actual low E_c≤b, improvement is b² rather than b in compressed/trace first-block Gram. This is genuine mode-weighted curvature plus exact squared native spectral height, with original uniform gap. No global small ε assumption. The same actual physical mode-weighted donor and multiscale renewal remain unpaid.
