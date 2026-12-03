# Isotropic averaged local scalar excess on the original strict-subpole seam

D06, Issue #300 / PR #303. Input f444955a09a074469102413dd786262c0eb5e346. Human operator Renko6626. Native ChatGPT Astra (astra_exact), independent native AI proof review (proof_audit), root integration. No Codex.

This extends D10 PR #304's [local scalar contact](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5fef69b6507b5608883f492d5d40fe3f39de9edf/n1/research/november_d10_volume_uniform_source_20261203/scalar_excess.md) and [common contact kernel](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5fef69b6507b5608883f492d5d40fe3f39de9edf/n1/research/november_d10_volume_uniform_source_20261203/reference_contact.md). Work on cubic lattice torus side P fixed, a=P/N, x=1+m>=x_->0, isotropic couplings and the exact original strict-subpole mass window, compatible tilings and logarithmic beta of PR #53 at 548321c0d44bf166c895ad11d69bf25978425a54. In particular all sixteen signed spin sectors have the common gap/rare-event input, not a generic physical Ward root.

For each possible quantization normal nu=0,1,2,3, let E_nu^s(F) denote the local equal-normal-slice intrinsic hole excess in the decomposition of the SAME full logarithmic mass Hessian in spin sector s. Use the original logarithmic mass coordinate with first variation a phi; let Ebar^s be the arithmetic average of the four E_nu^s. For smooth compact joint test F in the lifted chart we establish

    Ebar^T(F) = c_A/(x² a²) integral F(X,X) dX
       + (3/4)b_A integral sum_mu partial_{1mu} partial_{2mu} F(X,X) dX
       + O(a²) ||F||_{C^4}.                                     (C1)

Here c_A and b_A are actual finite-lattice all-AP coefficients (bounded, dependent on the volume and cutoff), not chosen identity counterterms made independent of thermal state. The first contact is divergent; its integral is rotationally invariant. Equation (C1) therefore proves O(a²) arbitrary physical rotation defect for this averaged intrinsic local excess. It does NOT bound the cyclic covariance of the full Hessian, match a common identity counterterm across physical periods, or prove D06.

## Exact original local mark in each normal

For normal nu define B_nu=x+W_tangential=(x+3)I-A_nu, ||A_nu||<=3. Its inverse is a sum of unitary transported tangential paths with q=3/(x+3)<=q_*<1. On spin-color site space the full scalar perturbation replaces six coherent spin-color rows in B by the identical spatial scalar matrix on twelve original Wilson modes. The original signed first mark at any such real symmetric gauge-dependent scalar spatial kernel H is

    M_s(H)=Z_s^-1 integral e^-Sg (d/dz) Pf[C(D_s+zH)]|_0 / Pf(C).

At nonsingular backgrounds, normalized fieldwise derivative is 1/2 Tr(D_s^-1 H), and the undivided derivative remains polynomial at singular backgrounds. This factor of one-half is already included in the coherent complementary exterior derivative dGamma[(B^-1/2 H B^-1/2)^T]; do not add it again. Exact source dictionary: [spatial_kernel_sources.md at 496b64](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md), (1),(2),(4), section 8, and [signed_scalar_susceptibility.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md), original source derivative.

A factor test phi tensor psi has mixed mark H=a²[phi psi/x−(phi B^-1 psi+psi B^-1 phi)/2]. For arbitrary joint F use its finite linear extension on each nu-slice, with h(y)=F(y,y), F_sym(y,z)=(F(y,z)+F(z,y))/2:

    H_nu(F)=a²[h/x−sum_{y,z}F_sym(y,z) Pi_y B_nu^-1 Pi_z].

The source dictionary is algebraic, including a periodic quantization normal: coherent closure then inserts fermion parity in the trace, rather than a positive density. The Fock transfer and each even mark commute with parity. The polar factorization used in scalar_excess.md remains algebraic; differentiate the same signed trace, since strict-subpole Z_s>0. This decomposes the full log-mass Hessian into the exact E_nu plus a cyclic covariance for each normal. Taking an average decomposes the same Hessian, not four different physical actions. The original AP positivity for a chosen normal with transverse signs and periodic parity relation are those of [critical_mass_all_ap_reflection.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md). No positivity of the P-normal state is used.

Write r_s=x M_s(Pi_0), K_nu^s(0,h)=x² M_s(S_nu,h), S_nu,h=sym(Pi_0 B_nu^-1 Pi_h) with sym(X)=(X+X^*)/2. Translation invariance gives K(y,z)=K(z-y)=K(y-z) (even for P closure, by the original scalar symmetric mark). The kernel form and diagonal subtraction of scalar_excess.md then hold algebraically:

    E_nu^s(F)=a²/x² [r_s sum_y F(y,y)−sum_y,h K_nu^s(h) F(y,y+h)],
    c_nu^s=r_s−sum_h K_nu^s(h),
    b_nu,ij^s=(2x²)^-1 sum_h K_nu^s(h) h_i h_j.

Here h runs over tangential residues, with symmetric lifts for ties. Under all AP quantize along every nu with positive trace; |K_A(h)|<=6q_*^|h|_1 and 0<=c_A<=6 by six coherent hole rows. These positive bounds follow from scalar_excess. P closure may instead be bounded by the ratio Z_A/Z_P times the corresponding positive AP operator bound, but we prove the stronger actual comparison next.

## Numeric local marked seam comparison (strict subpole only)

Use the exact common good event G and exceptional comass M of [critical_mass_subpole_signed_chessboard.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md), (1)–(5). On G all original orientations positive, ||D_s^-1||<=C beta. All-field positive lifted weights at all seams compare pointwise: log ratio B_N<=C N³ beta exp(-cN/beta), by [gapped comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_gapped_comparison_seams.md). They equal original weights on G and have identical lift prefactor. Their normalizations and the original normalizations differ relatively by <=epsilon_beta=C exp(-c beta²).

Choose the spin-frame representative for all changed seams at distance >=floor(N/2)-1 from site 0. This is a sitewise sign change of the Majorana variables with determinant one, leaving scalar marks and the original gauge event invariant. Let Sigma denote the endpoints of changed seam links, so D_s-D_A=P_Sigma Delta P_Sigma with bounded norm. Weighted conjugation of each finite-neighbor D on G by exp(±tau dist(.,0)), tau=c'/beta, changes it by O(tau). Taking c' small, the inverse of the weighted D has norm <=2C beta by Neumann perturbation. Hence every rooted row/column block to Sigma is <=2C beta exp(-tau dist(0,Sigma)); resolvent identity gives difference of rooted inverse blocks (0,h) and (h,0) <=C beta² exp(-cN/beta), which is enough even without restricting h near 0. For B_nu the uniform Neumann series gives rooted row norm to a seam <=x_-^-1 q_*^dist, and rooted block difference <=C q_*^dist. All winding path transport phases are retained by these inverse estimates.

For H=S_nu,h, rank costs at most 12 per ordered block, ||H||_1<=12 x_-^-1 q_*^|h|; its seam difference <=C q_*^dist. The good fieldwise derivative difference, factoring the rooted propagator, is <=C[beta² exp(-cN/beta) q_*^|h|+beta q_*^dist]. The positive good normalized weights differ multiplicatively by 1+O(B_N+epsilon_beta), so the good integral obeys this price plus C beta(B_N+epsilon_beta)q_*^|h|. Off G the degree-one undivided comass estimate |J_H|<=F_1 ||CH||_1/2 follows by skew Takagi expansion and remains valid at zero Pfaffians. The original normalized bad integral of F_1 is <=(beta/c)epsilon_beta, not an absolute ratio conjecture. Combining,

    |K_nu^s(h)−K_nu^A(h)|
        <= C[(N³ beta² exp(-cN/beta)+beta epsilon_beta)q_*^|h|
                 + beta q_*^dist].                               (C2)

The same/rooted bound for r_s uses the rank-twelve diagonal mark with no B term. Every fixed displacement moment of the difference is superalgebraically small at fixed P: sum over h of (1+|h|^j) times the right side costs at most C_j[N³ beta² exp(-cN/beta)+beta epsilon_beta+N^{3+j}beta q_*^dist]. Thus c_nu^s−c_nu^A and b_nu,ij^s−b_nu,ij^A are O(a^p) for every fixed p. Even the full C2-test E_nu^s−E_nu^A has this property with a^-2 site prefactor. No comparison of source marks on normalized absolute-Pf backgrounds is made. This numerical transport is restricted to the common strict-subpole source, not the general cap or tuned mass.

## Isotropic expansion and error

In all AP the action and spin character are exactly invariant under proper signed coordinate permutations. This maps each normal's actual kernels/marked source to the corresponding other normal, with the same c_A. The stabilizer of a normal includes paired sign flips and compensated coordinate permutations of the tangential directions, giving b_nu^A=b_A(I−e_nu e_nu^T), common b_A by axis permutation. For P even, ties in shortest lifts are split uniformly; any alternate tie convention costs an exponentially small tail.

Polarization and translation rewrite E_nu−C_nu as a²/(2x²) sum_{y,h}K(h) times

    F(y,y)+F(y+h,y+h)−F(y,y+h)−F(y+h,y).

The bracket equals a² sum_{ij} h_i h_j integral_[0,1]² D_ij F(y+uah,y+vah), D_ij=partial_{1i}partial_{2j}. Average h and −h using K(h)=K(−h); the first derivative of the integrand cancels. Taylor remainder is at most (7/12)a^4 |h|_1^4 p4(F) after taking the mixed derivative bound of total order four, since (1/2)integral (u+v)^2=7/12. For fixed h only y,y±h in the compact projection cube (side D) can contribute, at most 3(D+a0)^4/a^4 roots across spacetime; choose an embedded lift, use the periodic continuation. With |K_A(h)|<=6q_*^|h|, the uniform remainder is <=(21/4)a² (D+a0)^4 x_-^-2 M4(q_*) p4(F), M4(q)=sum_{h in Z³}|h|_1^4 q^|h|. In particular the all-AP discrete local derivative coefficient is b_nu,ij^A. The analytic estimate also works with symmetric tied lifts (the lifting measure has mass one per residue).

The average of I−e_nu e_nu^T is 3I/4. Thus the averaged local diagonal and derivative terms, after the superalgebraic seam comparison, are c_A/(x²a²) times a^4 sum F(y,y) and (3/4)b_A times a^4 sum trace D F(y,y). For the first replace a^4 sum by the integral at O(a^4) cost; for the second at O(a²). A valid C4 quadrature proof is iterated one-dimensional periodic trapezoid: 1D Poisson with fourth derivative L1 gives convergent sum |n|^-4; telescope over four axes, bounding remaining integrations or grid sums over the compact projections. Apply order two to the differentiated function. Equivalently centered-cell Taylor of the diagonal function through order 3 gives a²/24 correction times grid sum of its Laplacian; integral of the Laplacian vanishes and second-order quadrature of it costs a², so order four results. Do not use direct 4D Poisson at the borderline exponent four. c_A,b_A are bounded independent of cutoff, so the divergent leading a^-2 coefficient still incurs O(a²) quadrature error. This proves (C1).

The result is a spectator-free finite local decomposition of the actual original logarithmic mass Hessian; translation/stabilizer arguments for numeric coefficients cannot be transferred to arbitrary non-invariant spectators. It leaves the cyclic remainder completely open. It does not imply a common D10 reference-period identity subtraction, or Spin(4) covariance of the tuned full hierarchy.

## State-independent operator jet (separate, not numeric isotropy)

There is also a pointwise local prescription for this intrinsic excess. Subtract the exact diagonal mark a²[h/x−sym(h B_nu^-1)] before taking any state expectation. In the resulting bilocal mark replace the four-value bracket by a² sum h_i h_j D_ijF(mid,mid), where mid is the pair midpoint in a symmetric shortest lift. The mixed FTC now uses [-1/2,1/2]² and the first-order term cancels pointwise. The remainder is at most (7/48)a⁴|h|_1^4 p4(F), since half the square integral of (|u|+|v|)² is 7/48. Each ordered full original block has rank<=12, norm<=q_*^|h|/x_-, and only endpoints or midpoint in the support can contribute; their counts give

    ||H_res||_1 <= (21/8) a² (D+a0)^4 x_-^-1 M4(q_*) p4(F).

The original strict-subpole good inverse and degree-one bad comass estimate imply normalized residue O(a² beta) times the norm of any bounded same-background gauge spectator. This operator recipe is proper-hypercubic equivariant after averaging normals, not pointwise Spin(4) isotropic. No translation/stabilizer property of arbitrary spectator-weighted numerical coefficients follows.

Truncating B_nu^-1 by actual spin-signed Neumann paths of length at most n bounds its block remainder by x_-^-1 q_*^max(n+1,|h|), at most x_-^-1 q_*^((n+1)/2) q_*^(|h|/2). The diagonal/full H mark sum has trace-norm error O(a^-2 q_*^((n+1)/2)), second-jet sum O(q_*^((n+1)/2)). Choose q_*^((n+1)/2)<=(a/ell0)^5 for fixed ell0>0; physical range O(a log(ell0/a)) shrinks, and strict-subpole marked truncation error O(beta a³)=o(a²). This gives a common state-independent stencil; numerical comparison across physical periods remains open.
