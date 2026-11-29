# An actual fixed-stage quartic lower bound from root-gauge Fisher information

Issue #143 / draft PR #208, W5 (Issue #119), Wilson–Majorana C15. Human operator Renko6626. Independent derivation by OpenAI ChatGPT Dot, counterexample agent; separately attributed scope and algebra reviews below. Prior science c0f1ba066474ca6c36f5bcf0b0956f5e2a376fa0; original main fbff43738c1be9307ca4ab90b6ad1d73aeedc163. Inputs: October archive `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/{Patch,Block,History}.lean`, `YM/Branch/Covariant.lean`, `YM/Lattice/Scale.lean`; W5 physical direct odd-L kernel and open word supplier at `a901387556ac578738baa8c5e0c5360bcc865656`; pinned spin/reality at `72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md` and N15 at `17afe8b9a789252b287ff4faab11af546ad16052`. Use the actual deterministic forest/predictor comparison and real positive Pfaffian entropy in `coarse_lift_reference.md` §§2,4–5 and `actual_local_rms_bridge.md` §§4,7 (available unchanged at science pin 49502aa352ee30e68de972511631095af066b8d6). This note does not require the stronger marked connected chart quotes.

**Result at the stated fixed-stage scope.** On the actual bare law at V=I, signed m=m(β)→0 with |m|≤γ (including m=0), fixed odd L≥3, fixed patch J, fixed positive pin penalty p, and a sequence of admissibly large finite periods of polylogarithmic size, the actual degree-four retained logarithm has a canonical coefficient of absolute size at least c/β for all sufficiently large β, with c>0 independent of the chosen periods. This is an obstruction to putting the entire interaction outside a purely quadratic reference into an o(β^-1) rooted complete source budget when the retained radius h has a fixed positive lower bound. It is not a theorem about how to match/extract that quartic term, and does not prove the failure of all changing-stage calendars.

## 1. The actual law, gauge and source polynomial

Keep exactly the physical bare Wilson–Majorana first-block law using the pinned W5 direct single odd-ratio kernel. It is not identified with a composition of ratio-three kernels (the two coincide for one ratio-three step). The original physical source normalization, thermal sign and kernel are unchanged within this direct step. Let U be fundamental SU(2) fine links, k the complete tag array, V=I the prescribed coarse links, N_f the fine site count, N_c=N_f/L^4. Let
    S(U,k)= S_W(U)+p ∑_b price(P_b(U,k)^-1),
    price(g)=1−cos θ(g)=chord(g)^2/2.
Here P_b is the literal minimizing/fallback predictor and its original tags/likelihood are retained, not replaced by an auxiliary Gaussian measure. At the fixed fine β, omit only the common noise Haar normalization, so the probability density is proportional to
    w_β(U,k)= exp(−β S(U,k)) f(U) likelihood(U,k).
The scalar f is the actual positive bare oriented Pfaffian ratio, including L^(−6N_c). The uniform bare gamma=2/[L³(L²−1)] gap gives
    L^(−6N_c) γ^(6N_f) ≤ f(U) ≤ L^(−6N_c) 10^(6N_f)
uniformly throughout the admitted signed mass window; use the same mass at each given β throughout the integration, with no change of the physical law. Let F be the actual rooted forest, roots embedded coarse centers. Work on the exact root-fixed Haar slice U^F (not a replacement law). The full retained χ is fixed by the root-fixed subgroup H, so all retained-only coefficients are preserved under the exact Forest.pack integration. Let Y denote the actual sliced adjoint links (thermal signs are fixed and separate). The reference Y=I below means identity gauge transport and those same thermal signs.

Set M(Y)=D_W(Y,m)+Q(Y)^TQ(Y), A(Y)=M(Y)^-1, and
    D(Y)=L[I−Q(Y)A(Y)Q(Y)^T],  K(Y)=−C_c D(Y),
    E₂(Y)=½ χ^T K(Y) χ .
All matrices and physical coefficients are the original ones. The fixed-V output body-normalized retained polynomial is E_ν exp(E₂). Its log has degree-four term exactly
    K4 = ½ E_ν[(E₂−E_ν E₂)^2].
The square is an exterior-algebra product, not the absolute square of a scalar. Extracting any deterministic quadratic reference, including D#(V), leaves K4 unchanged. Write K0=K(I).

## 2. Strong global concentration on a deliberately growing-volume family

The previously proved all-tag forest/predictor comparison applies with its declared nonwrapping period/collar conditions. At V=I each reference fine link is identity. For any actual tagged configuration, the maximum fundamental chord of a sliced positive link is at most
    a_LJ P_max + N_max,
where a_LJ=(2L^4−1+L+32R(C_F+1))D_0, R=(J+4)L,
D_0=(8R+1)^2, C_F=max(2,alignCost(P)); P_max,N_max are maximum fine plaquette chord and maximum actual coarse predictor/pin mismatch chord. This follows by comparing each forest crossing first to its straight path and then to its actual all-tag predictor; the within-cell case costs no more. The actual_local_rms_bridge.md §4.3 already applies this deterministic inequality at the actual maxima, including rough configurations and all tags. No smoothness of the frame branch is required. Since P_max²≤2S and N_max²≤2S/p, if a sliced link has chord>ε then
    S(U,k)≥ c_* ε²,  c_*=[2(a_LJ+p^(-1/2))²]^-1 .
This bound is pointwise on every original tag, even rough fields. No independence of warning events is assumed.

For normalization, choose the product Haar ball around U#(I)=I with all link chords≤δ=β^-1/2 (β≥1). As in actual_local_rms_bridge §7, every fine face chord≤4δ; every actual pin mismatch≤C_pin δ with
    C_pin=L+128R D_0(C_F+1).
The energy satisfies βS≤N_f K_pin, K_pin=48+2p C_pin²/L^4. This holds for ALL original tags on the ball, and the complete likelihood sums to one pointwise. The independent probability Haar measure per positive link is at least δ³/24 (by the angle density), and there are 4N_f such links. Therefore the actual normalizer Z satisfies
    Z≥ L^(−6N_c)γ^(6N_f) exp(−N_f K_pin)(δ³/24)^(4N_f).
Using fmax and total tag likelihood one, the actual posterior of the global sliced bad event satisfies
    ν(max chord(U^F_e)>ε)
      ≤ exp[−β c_* ε²+N_f G_β],
    G_β=6log(10/γ)+K_pin+4log24+6logβ.                 (1)
This is a weak global tail, deliberately paid with N_f. It is not a volume-uniform local large-deviation theorem. It was derived using the original Haar integration even though the event is expressed in the sliced representative; root-fixed gauge invariance of the event, density and retained coefficients identifies the probability with the sliced probability.

Take a sequence of equal fine periods m_f divisible by L and by the required powers of four/any fixed preceding denominator, with all chart and geometry collars nonwrapping and m_f=O((logβ)^2). Such periods are large enough for the fixed-L,J patch and literal W5 period ≥100(B_f+1) whenever B_f=O(log²β), and for the analogous fixed-ratio coarse B margin by increasing the fixed prefactor. Then N_f=O(log^8 β). Set
    ε_β²=2N_f G_β/(c_* β).
Eventually ε_β≤1/2 and (1) gives bad probability≤exp(−N_f G_β), whereas ε_β^4=O(log^18β/β²)=o(β^-1). This is sufficient for a counterexample to a bound asserted uniformly over all such admissible periods, even though it does not show global goodness uniformly over arbitrary large periods.

## 3. Exact diagonal-color remainder, with volume-independent constants

On the good event each adjoint gauge link satisfies ||Y_e−I||≤2ε. Write
    Y_e=I+J_e+S_e,  J_e=(Y_e−Y_e^T)/2,
    S_e=−(Y_e−I)(Y_e−I)^T/2.
Thus J_e is real skew with norm≤2ε, S_e norm≤2ε². Orient reverses by transpose; seam signs are not expanded. This is exact on real orthogonal links. Use the original finite-length path formulas and bare resolvent to expand D(Y) around identity. For explicit conservative constants put ell=2(L−1), d=2ε, and
    C_Q=2ell+4·2^ell, C_M=16+2C_Q+4ell²,
    H_M=16+4ell .
The two Q bounds follow directly from path product expansion and within-cell Cauchy–Schwarz:
    ||Q−Q0||≤2ell ε,  ||Q1(J)||≤2ell ε,
    ||Q−Q0−Q1(J)||≤C_Q ε² .
Indeed for a path of at most ell factors the terms of degree ≥2 in the increments have norm≤2^ell d² (d≤1), and replacing the linear increment by J costs ≤2ell ε². The Wilson operator is affine in oriented link matrices, with eight hop norm costs≤1; so its remainder costs≤16ε². The Q-Gram remainder costs≤2C_Q ε²+4ell²ε²; the actual compact Q,Q0 norms≤1 give
    ||ΔM||≤H_M ε,  ||M−M0−M1(J)||≤C_M ε²,
    M1(J)=D_W,1(J)+Q1(J)^TQ0+Q0^TQ1(J).
Both real inverse norms≤γ^-1. Exact resolvent expansion yields
    A=A0−A0 M1(J) A0+R_A,
    ||R_A||≤ C_A ε²,  C_A=γ^-2 C_M+γ^-3 H_M²,
    ||A−A0||≤P_A ε, P_A=γ^-2 H_M.
Indeed the residual is −A0(M−M0−M1)A0+A0 ΔM A0 ΔM A. Multiplying Q A Q^T and subtracting its constant and first variation (terms Q1A0Q0^T, Q0A0Q1^T, −Q0A0M1A0Q0^T) gives a norm remainder at most
    C_D ε²,
    C_D=L[2C_Q/γ+C_A+4ell²/γ+4ell P_A+4ell² P_A].
All constants are finite at fixed L and independent of volume (last term used ε≤1). Hence
    D(Y)=D0+D1(J)+R_D,  ||R_D||≤C_D ε².               (2)
At identity every flat operator is spin/site matrix tensored with color identity, whereas every J_e is a Lie color skew matrix with zero diagonal. Every term of D1 is a sum of spin/site factors tensored with single J_e; all color-diagonal blocks of D1 vanish. Multiplication by C_c changes neither norms nor color grades. Thus every color diagonal block of K(Y)−K0 is bounded by C_D ε² on the good event. On all compact Y, ||K(Y)−K0||≤2L(1+γ^-1). From (1)–(2),
    E_ν||[K(Y)−K0]_{aa}||²=o(β^-1), a=1,2,3.       (3)
Here the norm is the full color block over all spin/site coordinates; stronger than the few coordinates eventually used. Also by direct resolvent replacement,
    ||D(Y)−D0||≤L[4ell/γ+H_M/γ²] ε
on the good event, and bounded on its complement, so ||E_ν K−K0||=o(1) uniformly in this growing-volume family. Centering (3) only decreases each scalar variance.

## 4. A fixed-size offsite block lower bound, retained covariance and Fisher information

First use m=0 for the offsite reference selection. Place the antiperiodic seam on a cell boundary by the identical fine/coarse sign-rephasing described in coarse_lift_reference.md §1 (or use the corresponding twisted covering representation). This is a unitary basis change preserving coefficient magnitudes and all original physical signs. At flat identity D0 is invariant under coarse translations with the actual signed thermal representation. Its spin/site kernel is color identity. Let v be a Fourier vector with temporal wave number k0=π/n0 (n0 is the coarse temporal period), spatial momenta zero, arbitrary unit spin/color. The actual flat Q0 is coisometric. Since M0 Q0^T v=(D_W+Q0^TQ0)Q0^T v, the exact Schur identity is
    D0 v = L Q0 A0 D_W Q0^T v.
Only boundary hops in the temporal direction contribute to D_W Q0^T v: inside each cell it is constant, and crossing to a neighbor multiplies by exp(±i k0), with the matched seam signs. Thus
    ||D0 v||≤(2L/γ)|exp(ik0)−1| ||v||.
Choose n0>4πL²/γ, possible eventually on the growing sequence. Then this norm ratio is <1/(2L). For v' at the same k0 and spatial k1=π (even spatial periods chosen), the all-compact reference energy bound Re D0≥W_c/(2L) gives Re⟨v',D0v'⟩≥||v'||²/L. The two Fourier spin symbols therefore differ in operator norm by >1/(2L).

For uniform finite-size extraction, use the earlier bare Combes–Thomas cell bound ||A0(X,Y)||≤(2/γ)exp(−α d(X,Y)), α=log(1+γ/16), and the same bound multiplied by L for offsite D0 after Q0 restriction. Select once a fixed integer R such that the periodic row tail at d>R is ≤1/(8L); the infinite sum over integer lifts bounds it, so R depends only on L,γ. Fourier difference cancels the onsite block and costs at most twice the total offsite row norm. Consequently the sum of offsite blocks of D0 within distance R is at least 1/(8L). At most (2R+1)^4 choices are present. One pair X≠Y therefore satisfies
    ||D0(X,Y;0)||≥ d_0 = [8L(2R+1)^4]^-1 .
Its 4×4 spin block after multiplying by the unitary C has at least one coordinate of absolute value≥d_0/4. Now restore the actual signed mass m=m(β). The reference resolvent difference bound of coarse_lift_reference.md §5 is ||D0(m)−D0(0)||≤L|m|/(2γ²). For m→0 the originally selected signed spin entry (C D0(m)) at this same pair is eventually ≥d_0/8 in modulus; set d_*=d_0/2 below. This estimate is uniform in volume and needs no assumption about a specific tuned critical-mass history. The pair and spin-coordinate selection can depend on the period; all lower constants are common and the separation is bounded. The physical gauge links and Fourier modes are not changed.

For fixed V=I, let G_X(t)=exp(t A_f) be a fundamental SU(2) gauge rotation at coarse root X, extended constantly over its full fine cell and identity elsewhere. Choose ||A_f||=1 and color axis3 so the adjoint generator has (1,2) entry of absolute value 2 (the exact pinned normalization). Its actual fine gauge action preserves the forest trunks and root slice, and the sliced Haar probability is invariant under this transformation (each free link is left/right translated). The physical f and Wilson body are invariant by their gauge covariance. The exact StepData.covary tag likelihood is unchanged pointwise at the SAME tag, including branch eligibility; the predictor transforms as G_X P_b G_Y^-1. Thus no derivatives of hard indicators occur along this compact gauge orbit. Only at most eight incident original positive coarse noise factors change; their log score derivative is
    S_X = X_A log w_β,
defined on positive likelihood sectors; any zero-likelihood tag stays zero under this orbit. The log noise is βp tr(relative)/2 plus a constant. Each second derivative along this root orbit has absolute value≤βp||A_f||²=βp by trace/operator norm of unitary relative transports and A_f². Therefore under the actual posterior, integration by parts along this Haar-preserving one-parameter map gives
    E_ν S_X=0,   E_ν |S_X|²=−E_ν X_A S_X≤8βp.        (4)
All terms are bounded at fixed β and finite volume; along each orbit dependence of the possibly rough predictor on this rotation is smooth by exact equivariance. The same integration by parts for a complex physical coefficient f_c gives
    |E_ν X_A f_c|² ≤ E_ν |f_c−E_ν f_c|² ·8βp.        (5)
This is the exact Schwarz inequality, not a positivity claim about Grassmann products.

Take f_c to be the K_{12}(X spin i,Y spin j) entry extracted above. Under any global simultaneous constant color rotation, the actual V=I, body, tag law, slice measure and source covariance are invariant, so E_ν K is color scalar by the elementary SO(3) commutant. In particular E_ν f_c=0. Along G_X(t), the retained K covariance acts at endpoints by the actual adjoint rotations; E_ν X_A f_c is twice (up to sign) the selected spin coordinate of E_ν K_{11}(X,Y). By §3 mean closeness, eventually |E_ν X_A f_c|≥ d_*/4. Thus from (4)–(5)
    E_ν |f_c−E_ν f_c|² ≥ d_*²/(128 p β).             (6)
The estimate is for the actual retained D(Y) under the actual posterior. This also separates robust variance information from the exterior quartic question, which needs a further argument.

## 5. Quaternionic sign-definite contraction of the actual quartic

Use pinned real orthogonal spin B=Cγ5=−I₂⊗ε, B^T=−B, B²=−I, B^TCB=C. On spin/site coordinates it acts sitewise. For any real adjoint links, the actual Q is real spin-independent and all Wilson matrices have pinned reality, so K^T=−K and conj(K)=B K B^T (with B extended trivially over colors). The same identities hold for the centered matrix k=K−E_ν K. These are exact on rough as well as warm fields. Restrict spin/site indices to complete spin blocks of X and Y from §4, d_s=8; B preserves this subspace. Keep only colors 1,2, with Grassmann generators x_i,y_i respectively. Denote A=k_{11}, D=k_{22}, F=k_{12} on this finite space. Then the restricted centered quadratic exponent is
    ½ x^T A x + x^T F y + ½ y^T D y.
For i<k, j<l the canonical coefficient q_{ik;jl} of x_i x_k y_j y_l in K4 is EXACTLY
    q_{ik;jl}=E_ν[A_{ik}D_{jl}−F_{ij}F_{kl}+F_{il}F_{kj}].
Extend q antisymmetrically in each pair. Contract in the same coordinate convention:
    Z=∑_{i,k,j,l} q_{ik;jl} B_{ik}B_{jl}
      =E_ν[(∑ B_{ik}A_{ik})(∑ B_{jl}D_{jl})]−2 E_ν||F||_F².  (7)
For the crossed term j↔l changes sign of B; the remaining contraction is
    ∑ F_{ij} F_{kl} B_{ik} B_{jl}=∑ F_{ij} conj(F)_{ij}=||F||_F²
by the exact pinned quaternionic reality. This avoids assuming ordinary scalar variance forces a Grassmann quartic. It includes the color-diagonal covariance that can in principle cancel at general rough fields. By (3), the first term of (7) has absolute value o(β^-1): the finite sums cost only d_s constants and Schwarz applies to the centered diagonal coefficients. By (6), the second term is at most −d_*²/(64pβ). Hence eventually
    |Z|≥ d_*²/(128pβ).
Because B is a signed-permutation matrix on the d_s spin/site subspace, at most d_s²=64 ordered summands in Z have nonzero weight, each of absolute weight one. At least one actual canonical quartet q satisfies
    |q|≥ d_*²/(8192 p β)>0.                            (8)
This is an actual nonzero quartic coefficient with a volume-independent lower constant along the chosen sequence, for |m|≤γ, m→0, V=I and fixed original L,J,p. No fixed-configuration or toy coefficient is used. The minus-log effective action has the opposite sign but the same magnitude.

## 6. Consequences and limits

If the full nonquadratic retained logarithm is to be represented by connected activities with genuine complete physical source supports and outgoing nonnegative support weight, choose a root at a retained site appearing in the quartet of (8). Any decomposition has total rooted coefficient price at least h^4|q| at fixed physical retained radius h (if radii vary use the minimum of the four). A purely quadratic reference cannot remove (8). Thus for h bounded below independently of β, no bound of order β^-11/10+o(1) can hold for that **whole quartic remainder** uniformly over this family. If only a bound at sufficiently small auxiliary mark radius is claimed, or a separate quartic reference is allowed and paid, the conclusion changes. The specific β_F^-11/10 rate is the strong October-style price under investigation in the preceding packets; Issue #143 itself asks for the exact identity and complete prices, while its W5 parent asks for level-only bounds and two-coupling matching. This is a refutation of the stated rate for the whole quartic in this fixed-parameter family, not of all possible W5 norms or the exact activity identity. The obstruction is to the original whole irrelevant absolute-price target, not the validity of the physical measure. It does not show an independent quadratic action adjustment can absorb a quartic coefficient, nor authorize altering the project criterion.

The literal Calendar.Fits (`YM/RG/History.lean`) has coverSize=ceil(log(hatBeta)^2), sizeT≥100(B+1), fitsPatch≥100(radius+1); `YM/Lattice/Scale.lean` imposes a period list of multiples of four, unbounded strictly increasing, multiplied by fixed stage denominator. Our sequence chooses periods compatible with these **single-stage** size and arithmetic requirements (and the separately declared fixed-ratio collars), with hatBeta comparable to actual fine β as in the fixed-stage late-entry regime. The comparison to β_F^-11/10 below means β_F comparable to this β; we do not identify unrelated stage temperatures. For a family varying the fixed stage's bar/late-entry parameters one can vary the starting period list; this note does not construct full fits for every other stage. In a single already fixed Calendar, a stage is a fixed β, J and L; J→∞ and monotone factors may force varying costs later. The lower constants here depend strongly on L,J,p and the β→∞ limit is fixed-stage. No proof that they obstruct every realized moving-stage history, or a specific unknown numerical calendar at a finite β. If the actual original smallness hypothesis is only along one chosen changing schedule and permits h shrinking or modified matching, further argument needed. Conversely a theorem claiming the whole fixed-L late-entry remainder is o(β^-1) uniformly in compatible periods is ruled out by (8).

No actual chart re-quotes or near/far connected-tree estimates are required for this direct concentration proof. The more powerful two-grade chart of quartic_leading_channel.md can also combine with Fisher directly on its summed physical tangent P at V=I (sum of n=0 near words equals Q0 Σ_{ell<s}T^ell Q0^T; its skew/reality follows from the complete powers, not individual words). This separately controls cold-inclusive covariance and potentially yields an obstruction uniform over arbitrary large periods where the two-grade actual quote is paid, but is not needed in (8). No general rough V, nonzero incoming W, later effective fermion, charged source admission, mass tuning, cross-scale or C15/C16 completion is asserted.

## 7. Verification and independently attributed scope review

Independent counterexample agent derived the direct all-tag growing-volume concentration route and exact matrix/Grassmann contraction, and executed the latter. Independent proof_audit separately derived the root-orbit Fisher formula from the fixed-flat conditional local RMS estimate and a sign-definite B-paired tangent quartic, using the near polynomial sum (not individual word symmetry); this is a second route to a lower bound conditional on the separately paid two-grade chart remainder. Both routes agree that a scalar coefficient variance alone is insufficient. We use the direct concentration route above for a lower bound that does not require the chart quote.

Independent fresh_scope_audit checked the source-pinned forest comparison on rough maxima, all-tag entropy and concentration, every displayed Q/resolvent/product remainder constant, signed thermal Fourier and CT offsite extraction, literal same-tag gauge covariance and smooth orbit despite hard branches, and the quaternionic contraction including diagonal covariance and 64-term coefficient extraction. PASS. It separately checked the signed m→0 extension using the uniform mass-resolvent estimate and the distinction between direct and composed kernels, as well as the original W5 Eq. (41) scope: the specific strong O(β_F^-11/10) budget is not stated in the frozen C15 catalog itself. No universal moving-stage obstruction or exact identity failure is asserted here.

Root replay: isolated Lean 4.36.0 / Mathlib v4.36.0, `cd lean-tools/audit; lake env lean ../../cliff40-09/QuarticOrbitLower.lean`, exit 0, no warnings. All 14 `#print axioms` declarations use only propext, Classical.choice, Quot.sound, no sorryAx. In particular full_quaternion_contraction, crossed_is_negative (no skew assumption on F), crossed_minus_direct, full_quartic_contraction prove the exact complex finite-index contraction (7); coefficient_from_sixtyfour proves the last coefficient extraction; centered_score, complex_score_cauchy, fisher_variance_lower and finite_fisher_lower prove the finite weighted Fisher algebra; paired_det and signed_exterior_coeff provide an alternative B-pair check. These do not formalize Haar integration by parts on the actual group, the pinned spatial reference or the physical large-β concentration proof, which are written analytic arguments with source citations. astra_exact independently implemented and compiled these 14 declarations. Fresh independent review separately compiled all 14 with the same axiom lists.

Root exact replay `python3 -I -B verify_quartic_orbit_lower.py` exit 0: 256 B-paired quaternionic determinant/exterior sign cases, 512 exact normalized positive-law Fisher and quartic log cases, 509 strict lower-minus-error controls; saturation, imaginary response, noncentered score and too-large error negatives. Root and independent counterexample replay `python3 -I -B verify_quartic_fisher_contraction.py` exit 0: 72 exact complex-rational full Grassmann contraction instances (d_s=2,4,8), including a rank-two negative control with nonzero ordinary variance but exact diagonal-color cancellation. These are algebra controls, not simulations of the actual conditional law. All reviewers are separate same-family AI agents, not external human referees. No score, criterion, regulator, original source radius, or official milestone alteration.
