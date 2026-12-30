# Actual odd spin-one sharp SVD and fixed-cap 1/65 compact core exclusion without force-small premise

Signed /root/d01_low. Research only. Refines a994 actual shared curvature-energy four-filter, combines with U10 f7e0419 exact dual lattice potential and unrounded c97/07aeff kinetic. The result at FULL original represented cap 1/60 is still below required physical strong-action threshold. But at the fixed represented cap 1/65, only modestly below it, the improved unconditional deterministic two-chirality threshold exceeds physical action threshold. This expands a genuine near-micro enclosing core subclass from shrinking cap to fixed cap 1/65, without any force-small premise. UPDATE: the 1/65 subclass threshold is superseded by the full-original-cap joint pointwise potential c231465b. This note is retained as its supporting sharp odd spin-one SVD lemma and earlier threshold comparison, not an additional independent closure.

## 1. Sharp pointwise odd spin-color singular bound

Use actual O0=−Σ_i γ_i D_i, with D_i real 3×3 color skew cross product determined by original force filters a994. Denote color vectors d_i∈R³. The 4×3 real matrix of d_i admits SO(4)×SO(3) singular decomposition with three signed singular values d1,d2,d3 and fourth direction zero (use the null fourth direction to adjust one orientation, retaining a possible signed singular value). The spin representation of SO(4) conjugates the γ tuple by a unitary preserving chirality, and SO(3) rotates/skew-conjugates the actual color cross product; singular norm of the off-Weyl block unchanged. In Weyl basis choose the first three γ off-diagonal maps to be i times the three Pauli matrices (the fourth identity). Thus the transformed chiral block, up to a harmless overall sign/unitary, is the Hermitian 6×6 Pauli-color operator
    A=Σ_{j=1}³ d_j σ_j ⊗ L_j,   L_j=i cross(e_j).
Here L_j Hermitian spin-one generators, Tr(L_jL_k)=2δ_jk, Tr(L_iL_jL_k)=i ε_ijk (direct cross product matrices). Time reversal on spin-half, tensored with real-color complex conjugation, is antiunitary square −1, sends both Pauli and L_j to their negatives and commutes with A. Hence the three eigenvalues λ1,λ2,λ3 occur with multiplicity two. Put s=Σ d_j² and p=d1 d2 d3. Trace identities give Σλ=0, Σλ²=2s, Σλ³=−6p; characteristic polynomial λ³−sλ+2p. Other gamma/sign conventions can reverse p and leave singular bound. Since |p|≤(s/3)^(3/2), any |λ|>2 sqrt(s/3) would have |λ³−sλ|>2(s/3)^(3/2) by monotonicity above that threshold, contradiction. Therefore actual top singular satisfies
    ||O0(x)||op² ≤ (4/3) Σ_i |D_i(x)|²,
sharp for three equal singulars. This replaces factor2 in a994 with exact4/3. It does not assume any independence or flatness of the actual force vectors.

Recall a994 exact global T=Σ actual raw adjoint chord², fσ=||F_mid^σ||₂ and R_high=T−f_+²−f_-²≥0. Actual force single-high filters from each plane cost ≤R_high and D_i is sum of three such terms. Hence
    O0²_pot(x):=||O0(x)||op² ≤4 Σ_{ordered i≠j}|A_ij(x)|²,
    Σ_x O0²_pot ≤4 R_high,  sup O0²_pot ≤48 δ²,
    ||O0²_pot||₂ ≤sqrt(192) δ sqrt(R_high).                 (1)
All actual fields same curvature, no new potential or endpoint force. Actual W2 true sum T, sup6δ² and norm₂≤sqrt6 δ sqrtT.

## 2. Actual unrounded kinetic with unrestricted odd term

Fix represented actual total cap δ≤δ_cap. Reuse f7e exact c97 constants
    cδ=sqrt(1−δ²/4), eδ=3δ/(2cδ)+(1+δ/(2cδ))3δ/4,
    kδ=(1+δ/(2cδ))/4, v_max=4δ+6kδδ²,
    λ_s=[1+sqrt(1−16eδ−v_max−12δ)]^-2,
    a_o=(3δ²/cδ)(24+6δ), b_o=6δ²/cδ.
All denominators positive at the admitted cap. True Γ parity and polar identity give for any true compact AP nearzero chiral vector with d=o(G)
    G² ≤ eδ G²+<Vσ+kδW2>+λ_s(||Lw||²+||Ow||²)+o(G²).
Choose numeric Young t=8/5 for L, s_o=5/4 for O=O−O0+O0 (separate from s in §1):
    ||Lw||² ≤16(1+t)eδ² G²+(1+1/t)v_max <Vσ+kδW2>,
    ||Ow||² ≤(1+s_o)(a_o G²+b_o<W2>)+(1+1/s_o)<O0²_pot>.
Use the true 07aeff remainder for O−O0; no force assumption. Set
    κ=1−eδ−λ_s 16(1+t)eδ²−λ_s(1+s_o)a_o,
    μ=1+λ_s(1+1/t)v_max, K=μ kδ+λ_s(1+s_o)b_o,
    F=λ_s(1+1/s_o).
Then κG²≤<μ Vσ+K W2+F O0²_pot>+o(G²). For V_eff,σ the actual multiplication in this last expression, use (1) and true clover Vσ=√(8/3)|F_mid^σ|:
    ||V_eff,σ||₂≤A fσ+B sqrt(R_high)+C sqrt(T),
    ||V_eff,σ||∞≤U,
    A=μ√(8/3), B=F√192 δ, C=K√6 δ,
    U=4μδ+6Kδ²+48Fδ².
At cap δ_cap use lower κ and upper other constants (all monotone directions in these formulas). Apply actual f7e dual potential C_S||V||₂+c_*||V||∞ to true scalar cutoff η|w| on an actual compact AP patch, with genuine loss (1+ε_C0)^2 from ae76, C0 fixed chosen large. If both chiralities have true nearzero vectors, sum their necessary inequalities and use f_+²+f_-²+R_high=T to bound A(f_++f_-)+2B sqrt(R_high)≤sqrt(2A²+4B²)sqrt(T). Since fundamental energy E≥T/8, necessary
    E ≥ (1/8){ 2[κ/(1+ε_C0)^2−c_* U] /
                     [C_S (sqrt(2A²+4B²)+2C)] }²−o(1).       (2)
The numerator must be positive (it is in the following caps). No hidden use of the two zero vectors sharing norm profiles or actual force smallness.

## 3. Honest numerical fixed-cap threshold

At FULL original δ_cap=1/60 the above threshold with ideal ε_C0=0 is about6.5834, still BELOW physical32π²/45≈7.0184. No full-cap closure.

At the genuinely fixed smaller represented cap δ_cap=1/65, not required to tend to zero, conservative outward bounds by elementary squaring/positive rational arithmetic are
    eδ<.034705, kδ<.251924, v_max<.061897,
    λ_s<.478784, a_o<.017108, b_o<.001421,
    κ>.9228, μ<1.0482, K<.2657, F<.8619.
These give A<1.7118, B<.1838, C<.01002, U<.07470. With C_S<.09747 and c_*<.23202 the lower expression in (2) at zero cutoff loss is >7.08. For example sqrt(2A²+4B²)+2C<2.46865, and direct positive ratio squaring verifies >7.08. Choose FIXED C0 large so genuine cutoff loss lowers this bound by less than .01, and E_cut=7.06. Then two-chirality nearzero states are impossible for actual E<E_cut with strict margin. E_cut>32π²/45 and E_cut<2π²/e, both strict. An even stricter cap or action cutoff is allowed. No numerical root approximation relied upon for the inequalities, only outward stated bounds.

## 4. Actual fixed-cap localized zero subclass

Use the original actual small-total-shell critical gauge acb215 and cutoff as in NP4d584/U10 f7e, preserving true inner links and extending flat exterior on a compact auxiliary AP torus of side FIXED C0R. Suppose an actual original chiral zero vector localized with o(1) tail in core radius R, and **all actual enclosing adjoint half-chord norms ≤1/65**, total enclosing fundamental E<E_cut−fixed margin; genuine buffered total shell o(1). The true comparison has inner cap ≤1/65, transition cap →0, genuine admission, total E<E_cut. Actual original cutoff vector gives d=o(R^-1) by endpoint locality. True compact native index must be zero because of original exact global action lower2π²/e for nonzero index. Exact paired nonzero native GW heights (or balanced exact kernel if present) supply genuine normalized chiral nearzero vectors in BOTH signs, d=o(R^-1), and AP anchored G≥c/(C0R). Then (2) excludes. This uses no small-force hypothesis unlike f7e, no weak δ_N→0 or altered raw fit, and no appeal to bfe asymptotic weak-clover theorem at a fixed cap.

Consequently the earlier NP a853/4d584 actual adaptive shell and high-action trace argument can be used on the broader near-micro class where the enclosing core has this FIXED represented cap (choose E_* between32π²/45 and E_cut, e.g. 7.04), giving its actual positive absolute source exponent after same original onsets. This final stochastic composition needs its exact source rostering as 4d584. It does not show the remaining original cap band (1/65,1/60] is atypical at a localized zero center, or that localization is near-micro. No general charged pressure or score.
