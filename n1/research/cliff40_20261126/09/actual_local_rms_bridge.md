# Actual conditional Schur admission from local RMS defects, and an averaged bare-body bound

Task #143 (cliff40-09), Wilson–Majorana C15, reference interface to C16. Human operator Renko6626; author OpenAI ChatGPT Dot (RenkoC137); distinct internal AI mathematics, exact-algebra and fresh scope reviews. Continuation of PR #208 science `f2300edcc94e4a3ff00fbe0ba757d3421c6eb0a7`, original main `fbff43738c1be9307ca4ab90b6ad1d73aeedc163`. All output stays in the declared 09 directory.

**Result.** One can bound the actual generated quadratic operator at a fixed coarse V by the RMS defect in each local cell under the **same actual normalized tagged conditional measure**, without a global simultaneous good-field event, without a volume factor, and without a conditional independence hypothesis. We also prove an actual, volume-uniform bound on the local defect moment averaged over the physical positive coarse **body marginal** of a bare Wilson/Pfaffian block, and a corresponding exponentially weighted endpoint-row value bound averaged at each fixed root. This is not a uniform fixed-V moment, connected-activity norm, full conditional chart theorem, or signed terminal physical measure. A rough coarse plaquette gives an exact obstruction to demanding that every V have uniformly vanishing local good-event failure probability.

Inputs: PR208 `coarse_lift_reference.md`, `root_fixed_source_slice.md`; W5 pins `a901387556ac578738baa8c5e0c5360bcc865656` (odd-ratio physical matching, compact inverse gap and normalized conditional law, local Pfaffian reweighting), `8014eea95b68db9e201be6f1b2e8929e86e68a15` (fermion/connected_majorana_log.md (5),(18)--(30), and W5 even algebra); #142 handoff 7169243367. October archive `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, YM/Wilson/Law.lean energy,bare,prior; YM/RG/Block.lean chosen,noise_mass,density_total,isKernel; actual Patch/FrameMin/Branch and Tree/Cut as in preceding packet. No change in source normalization, pin, thermal prescription, or criterion.

## 1. Exact normalized quadratic output

Fix the actual odd L and admitted signed mass |m|≤gamma, gamma=2/[L^3(L²−1)]. All compact bare inverses have norm ≤1/gamma. Let U#(V) be the actual-coarse-link lift of the previous packet. The original forest F fixes the embedded coarse roots, and U^F is its gauge-fixed configuration; retained spin/color transforms trivially for this gauge fixing. Keep the complete tagged law

    ν_V(dU,k) = ρ(U) f(U) likelihood(U,k) noise_β(prediction(U,k),V) dU / Z(V),

with Z(V) the ACTUAL scalar coarse body (sum over original tags). It is positive and finite in the admitted real body class. No single tag, chart, good set or local sector is renormalized separately. All statements using this probability require its positivity; a signed law would need a separate total-variation estimate. The bare spin seam is on a cell boundary and translated consistently with the fine/coarse fields and Q.

In the Gaussian case W=0, at zero external sources the normalized polynomial at fixed U is exp(-chi^T C_c D(U) chi/2), D(U)=L(I−Q_U M_U^-1 Q_U^T), physical L factor unchanged. Its body is one and its first nonconstant degree is two. The degree-two term of the negative logarithm of its actual conditional expectation is exactly its expected quadratic, since all powers of the nonconstant polynomial beyond the first have degree≥4. Thus

    D_out(V)= E_{ν_V} D(U^F).

This is the actual generated quadratic coefficient, not a freely chosen reference. U and U^F give the same retained-only matrix because the fine frame change fixes every embedded root. For the full linear fine source dictionary F=I, the other two degree-two kernels before root-fixed projection on the slice are B_U=√L M_U^-1 Q_U^T and S_U=M_U^-1 C_f^-1 (with the original mixed/contact signs). Project the complete source polynomial by the exact joint root-fixed Haar projection of the previous packet. At degree two it is a fixed linear projection of these coefficient kernels; do not separately apply it to higher-degree factors.

## 2. Local deterministic-vector RMS bound, no inverse decay needed

Use the actual U^F and reference U# at a fixed V. For each fine cell X let ε_X be the maximum operator norm of the difference of adjoint links over all positive and negative oriented links incident to X, including reverse links, intra-cell paths and all crossing directions. The spin seam sign is the same for both operators. Thus 0≤ε_X≤2. Let

    σ(V)² = sup_X E_{ν_V} ε_X²,
    ℓ = 2(L−1).

Every Q path stays in its own cell and has length≤ℓ. Real-unitary telescoping gives the block norm ||(Q_U−Q_0)_X||≤ℓ ε_X; use the normalized row Cauchy bound L^-2 sqrt(L^4)=1 and the convex actual all-shortest-path average. Both real Q_U and Q_0 are contractions, with Q_0 a coisometry; do not assume a nonflat averaged Q_U is a coisometry.

For any **deterministic** fine vector u and coarse vector v at this fixed V, block diagonality and the definition of σ give

    (E ||ΔQ u||²)^1/2 ≤ ℓ σ ||u||,
    (E ||ΔQ^T v||²)^1/2 ≤ ℓ σ ||v||.                              (1)

Each of the eight oriented Wilson hopping differences acts on a deterministic neighboring site vector with link norm defect bounded by ε_X at that site or its incident cell; the spin projector has norm≤1. Summing squared component norms and using the bijective lattice shift gives RMS≤σ||u|| for each hop, including the fixed absolute-unit seam sign. The diagonal mass cancels. For the Q-Gram difference use exactly Q_U^T ΔQ + ΔQ^T Q_0, with random Q_U^T norm≤1 and deterministic Q_0 in the second term. Minkowski in L²(ν_V) gives

    (E ||ΔM u||²)^1/2 ≤ (8+2ℓ) σ ||u||.                            (2)

These inequalities do not hold as stated with an arbitrary correlated random vector u in place of a deterministic one; use the resolvent split below.

Write R_U=M_U^-1, R#=M#^-1 at the same actual mass. The difference of the Schur products is exactly

    Q_U R_U Q_U^T − Q_0 R# Q_0^T
      = ΔQ R_U Q_U^T + Q_0 R_U ΔQ^T − Q_0 R_U ΔM R# Q_0^T.

For fixed deterministic coarse unit vectors v,w take the bilinear pairing. In the first term move ΔQ^T to the deterministic left v; then use (1), Cauchy on the probability law, and the pointwise norm ≤1/gamma of the remaining inverse/contractive Q factors. For the second term ΔQ^T is on the deterministic w. For the last term R# Q_0^T w is deterministic at this fixed V, so (2) applies before paying R_U's uniform bound. Taking the supremum only AFTER the expectation over these deterministic tests gives

    ||D_out(V) − D#(V)|| ≤ C_RMS σ(V),                             (3)
    C_RMS = L [ 2ℓ/gamma + (8+2ℓ)/gamma² ].

No analogous bound on E ||D(U)-D#|| is asserted from σ(V). This is precisely why there is no E sup_X or number-of-cells factor.

For the mixed and contact kernels, apply the same deterministic-vector argument to R_U ΔQ^T − R_U ΔM R# Q_0^T, and −R_U ΔM R# C_f^-1, respectively. The complete Gaussian degree-two expected-kernel bounds on the original forest-frame slice are

    ||E B_U − B#|| ≤ √L [ℓ/gamma + (8+2ℓ)/gamma²] σ(V),
    ||E S_U − S#|| ≤ [(8+2ℓ)/gamma²] σ(V).                         (4)

This is a matrix norm, not the canonical coefficient sum with all physical source radii. For the physical degree-two kernels after root-fixed Haar projection, each color action on the fine leg is orthogonal and on the retained leg trivial; averaging the left/right block transforms is contractive in operator norm. The reference is projected by the SAME map; (4) thus applies to the projected kernel differences at degree two. For higher-degree products one must use the joint projection, not multiply projected degree-two kernels. No source/contact is dropped, and the exact full original polynomial remains as defined in W5.

## 3. Actual admission test and interaction correction

For each cell define a local good event by the complete paired patch/forest plaquette conditions and actual tagged pin mismatch of coarse_lift_reference.md (3), including every used incident link. For thresholds t_f,t_c and actual multiplier W from that packet, its deterministic fundamental error bound is d_0. With p(V)=sup_X ν_V(cell X bad), compactness bounds ε_X≤2 on the complement and ε_X≤2d_0 on good. Therefore

    σ(V)^2 ≤ (2d_0)^2 + 4 p(V).                                    (5)

This is a LOCAL moment bound. It permits probability one that SOME cell is bad. Only the actual conditional law may be used; the Gaussian dice catastrophe probability is not automatically p(V).

For the actual reference next pin ratio L', define C'=L'^3(L'^2−1)/8, gamma'=min(1,1/(4 L C')). The preceding packet proved reference gap≥gamma'/2 on |m|≤min(gamma,gamma' gamma²/L). Consequently, at any fixed V on that mass domain, if

    C_RMS σ(V) ≤ gamma'/4,

then Re(D_out+Q'^TQ')≥gamma'/4. A directly falsifiable sufficient local probability allocation is 4p(V)≤(gamma'/(4C_RMS))²−(2d_0)², with a nonnegative right side. This proves actual quadratic next-pin admission at that V, conditional only on the stated RMS price and uniform bare input gap. It does not establish the bounds at the actual full set of V in the RG trajectory or the other required source/locality/irrelevant estimates.

There is a precise bounded interaction extension when D is still the bare Wilson input and the complete shifted incoming even W satisfies the W5 connected Majorana logarithm hypotheses **uniformly on the actual integration domain**, including all rough sectors, at the original radii. In (30) of the pinned W5 theorem let B_W(U) denote the added quadratic retained coefficient through the conventional half-skew form, with the original signs. At zero other sources the body-normalized even polynomial has no degree one. Therefore exactly

    D_out(V)= E_{ν_V} [ D(U)+ B_W(U) ],

where f in ν_V now includes the ACTUAL interacting zero-source expectation. If the shifted W5 rooted logarithm bound is b_W=ε/(1−q), and h_chi is the minimum strictly positive original retained radius, then

    ||B_W(U)|| ≤ b_W / h_chi².

Indeed the coefficient of each canonical chi_i chi_j with i<j is the signed entry of C_c B_W (no extra two), and each retained endpoint belongs to the original vertex support in the W5 source norm. Each absolute row sum is bounded by the full rooted degree-two price divided by h_chi²; by skew symmetry the same column bound holds. Use the Schur matrix norm inequality and the unitary C_c. Subtraction of the scalar zero-source log changes no quadratic coefficient. This is valid only under the complete shifted W5 norm; a Healthy-only estimate, or an unshifted W estimate, is insufficient.

Actual admission now follows from C_RMS σ(V)+b_W/h_chi²≤gamma'/4 under that same modified ν_V. More generally, a separately proved actual integrated row/column envelope for B_W could be used. No claim that the bare reference f or local probability controls the changed W body. Later effective non-finite-range D requires an independent RMS perturbation and inverse supplier; do not reuse eight bare hops as its full operator.

## 4. Exact ACTUAL averaged local moments for a bare positive body

This section assumes the first bare Wilson body ρ(U)=exp(−β S_W(U)), W=0, β≥1. S_W is the actual sum of positive face prices, six unoriented positive-axis faces per fine site, as in YM/Wilson/Law.lean. At each fixed β fix the admitted bare m for all comparisons (even if m is chosen as a function of β). Let N_f=L^4 N_c, and

    Z_β=∫ exp(−β S_W(U)) f(U) dU.

Because the original tag weights sum to one and noise normalizes against probability Haar, integrating the complete actual tagged joint probability over V gives the fine marginal exp(−β S_W)f/Z_β. Its coarse V marginal is μ_β(dV)=Z(V)dV/Z_β. This is the actual positive coarse BODY marginal, not the terminal signed partition function after all retained Majorana integrations.

### 4.1 Wilson energy, with the actual Pfaffian retained

Uniform bare accretivity and norm<10 imply for the actual positive oriented Pf ratio

    L^(−6N_c) gamma^(6N_f) ≤ f(U) ≤ L^(−6N_c) 10^(6N_f).

This uses singular values of M and the positive square root of det M magnitude; no uniform closeness of the full f to 1 is assumed. Choose δ=β^(-1/2)≤1. On the event each independent Haar positive link has angle θ≤δ from identity, chord≤δ and each face price≤(4δ)²/2=8δ². SU(2) probability Haar has angle density (2/π)sin²θ; using sinθ≥θ/2 for 0≤θ≤1 and π<4 gives ball probability≥δ³/24. There are 4N_f positive links and 6N_f faces. Thus

    Z_β ≥ L^(−6N_c) gamma^(6N_f) exp(−48N_f) (δ³/24)^(4N_f),
    Z_(β/2) ≤ L^(−6N_c) 10^(6N_f).

The numerator Z_(β/2) uses the SAME fixed m and f, not a changed mass trajectory. By exact exponential tilting and Jensen, under the actual fine marginal,

    E S_W/N_f ≤ Ebar_β,
    Ebar_β = (2/β)[6 log(10/gamma)+48+4 log24+6 logβ].             (6)

No thermodynamic limit or large-field chart was substituted. Block translations by L preserve the centered cell partition and the Wilson action. On the antiperiodic spin covering they act by signed permutations of fine/coarse field coordinates compatible with the aligned seam and Q; M transforms by unitary conjugation, so the positive Pf ratio is invariant. Hence the fine marginal has this coarse translation invariance. Each fine plaquette orbit of a fixed offset/orientation has exactly N_c members. All face prices are nonnegative and their sum is S_W; it follows for every individual plaquette p that

    E_joint chord(U_p)^2 =2 E_joint price(U_p) ≤ 2 L^4 Ebar_β.     (7)

We do not assume invariance under every single fine-site translation or rotation.

### 4.2 Actual noise mismatch

Conditional on the actual U and tags, the coarse links are independent **only in this forward sampling conditional**, drawn from the original normalized noise. For any one b the relative mismatch V_b P_b^-1 has probability-Haar density proportional to exp(−a price(g)), a=β*actual kernel penalty>0. Set t=price(g)=1−cosθ∈[0,2]. Its density is proportional to t^(1/2)(2−t)^(1/2)exp(−a t). Integrate the derivative of t^(3/2)(2−t)^(1/2)exp(−a t) over (0,2); endpoint terms vanish and derivative is integrable. Dividing by the normalization gives

    a E t = 3/2 − E[t/(2(2−t))] ≤ 3/2.

Therefore each actual pin mismatch satisfies

    E_joint chord(V_b P_b^-1)^2 ≤ 3/a.                             (8)

This bound is exact for the ACTUAL joint law, including f, and not an estimate on the posterior at fixed V. No multiplication of posterior marginal probabilities is involved. Vanishing at late β requires β*penalty→∞ (e.g. fixed positive penalty).

### 4.3 Local defect bound without any good-field restriction in the joint average

For a cell X choose a fixed rectangle collar of radius R_loc=(J+6)L+2 about its embedded root containing all paired local patches and forest paths that compare every incident oriented link to U#. Require the actual nonwrapping period margin as in coarse_lift_reference.md (for several fine periods use the minimum). Let P_X be the maximum fine plaquette chord in that collar, and N_X the maximum actual pin chord over its at most eight incident coarse positive/reversed bonds. A conservative number of face reads is N_P=6(2R_loc+3)^4; all actual paths/flags are still retained.

The deterministic path and minimizer comparison of the previous packet is valid with thresholds replaced by the actual maxima, even if the bounds are large. Set R=(J+4)L, D_0=(8R+1)^2, C_F=max(2,alignCost(P)) and A_LJ=(2L^4−1+L)D_0+32R(C_F+1)D_0. It gives, pointwise over all real U,k,V,

    ε_X ≤ min(2, 2[A_LJ P_X + N_X]).

The comparison uses the actual predictor for all branches; it does not require minimizer analyticity or small curvature. At large maxima it is just a possibly vacuous upper bound. By (7),(8), max-square≤sum of squares and Minkowski,

    σ_joint := sup_X (E_joint ε_X²)^1/2
       ≤ min(2, 2[A_LJ sqrt(2 N_P L^4 Ebar_β)+sqrt(24/a)]).         (9)

For fixed L,J and positive fixed penalty, this is O(sqrt(logβ/β)) uniformly in volume, all admissible forests and all local roots. This is an ACTUAL local defect moment of the positive coarse-body JOINT law. It yields a conditional estimate for a fixed cell on most V by Markov, but NOT a uniform bound on σ(V)=sup_X(E_{ν_V} ε_X²)^1/2. In particular sup_X may not be moved inside the coarse body expectation. No future claim of all-depth admission or cutoff uniformity for varying L,J follows from this fixed-geometry late-entry estimate.

## 5. Actual averaged endpoint-row value, no sup over V

We can exploit (9) without committing the false interchange just mentioned. Here keep W=0. Use fine-cell block kernels of the original bare M^-1 and its lifted reference. Conjugate by exp(α d(cell,cell0)) with α=log(1+gamma/16). The Q Gram stays within cell; only Wilson hops crossing at most one cell contribute. Their total operator perturbation ≤8(expα−1)=gamma/2. Both real inverse norms of the conjugated operators are ≤2/gamma. Consequently

    ||R_{XY}|| ≤ k(X,Y)=(2/gamma) exp(−α d(X,Y)),

with periodic cell nearest-neighbor distance, for both actual and reference. This is the deterministic cell Combes–Thomas bound, not a chart probability or gauge-read support. For any endpoint weight 0≤a_e<α (distinguish from noise a), define

    K_e = (2/gamma)[(1+exp(−(α−a_e)))/(1−exp(−(α−a_e)))]^4.

The periodic row sums of exp(a_e d)k are bounded by K_e.

For ΔQ the block norm ≤ℓ ε_X. Each of the eight fine hopping shifts can split its cell-X row into at most two target cells (same X or its directional neighbor); each block difference costs at most ε_X. The QGram difference is diagonal in cells and costs≤2ℓ ε_X. Thus there are deterministic nonnegative block prices c_{XY} supported at distance≤1, with row sum≤16+2ℓ, such that ||ΔM_{XY}||≤c_{XY} ε_X. No actual random row norm is replaced by a deterministic sup on a random vector.

Insert precisely these kernel bounds in the Schur product expansion in §2, apply triangle inequality before expectation, then sum over endpoints with exp(a_e d) using submultiplicativity of weights. The inserted ΔM pays at most exp(a_e) for its one-cell step. At each fixed root X we obtain

    E_{μ_β} ∑_Y exp(a_e d(X,Y))
           ||(D_out(V)−D#(V))_{XY}||_op
       ≤ L [2ℓ K_e + (16+2ℓ) exp(a_e) K_e²] σ_joint.             (10)

Proof of order: first the conditional expectation of each block is bounded by expectation of its norm; then integrate μ_β and use the actual joint law. Each coefficient in the resulting nonnegative sum has a deterministic kernel weight times E_joint ε_Z≤σ_joint, even though ε and actual inverse are correlated. Sum the deterministic kernels, THEN take sup over roots if desired. For mixed and contact kernels the same proof gives respectively √L[ℓ K_e+(16+2ℓ)e^{a_e} K_e²]σ_joint and (16+2ℓ)e^{a_e}K_e²σ_joint. For the physical Gaussian degree-two source coefficients the fixed Haar projector averages orthogonal transformations on the two endpoint cell blocks, so each projected block difference satisfies the same value bound. This does not control the higher-degree source products by independent projection.

This is a volume-uniform actual **averaged rooted endpoint value** estimate. It is neither E_{μ_β} sup_X of the row norm, nor the supremum over V in the Healthy coefficientwise norm, nor a literal local gauge support decomposition. Under its hypotheses the value bound vanishes as β→∞ fixed geometry. At a chosen X Markov gives a body-marginal probability bound for large conditional rooted error there, not simultaneous control of all X. No conclusion of actual pointwise next-pin admission at arbitrary V follows from (10) alone.

## 6. Why the uniform all-V good-event route cannot work

Take a fixed coarse plaquette with chord(V_p)=c>0. If the four bond neighborhoods satisfy the entire fine plaquette bound t_f and their actual tagged pin mismatch bound W t_c, then previous predictor path comparison gives chord(V_b W_b^-1)≤4(C_F+1)r_p+W t_c for each side, with r_p=8R D_0 t_f. The product of the four straight root-to-root fine transports is a fine square of side L, filled by L² elementary plaquettes in the declared paired patches. Telescoping products and filling gives

    c ≤ L² t_f + 4[4(C_F+1)r_p + W t_c].

For thresholds sufficiently small at fixed geometry and W this is impossible. Thus at that fixed coarse V the union of four corresponding local failure events is **certain**, under any conditional law on U and tags. At least one event has conditional probability≥1/4. This rules out sup over every compact V of the local good-event failure probability tending to zero. It does not prove that the actual D_out gap fails, that the physical measure is ill-defined, or that a different direct coercivity approach cannot treat rough sectors. It shows why the actual admitted-history/rough compensation structure is essential if using (5) as a uniform criterion.

## 7. ACTUAL pointwise admission on the entire flat coarse subdomain

There is a stronger nonempty fixed-V result, beyond the joint average, if the coarse V is flat (all coarse plaquettes are identity, with arbitrary torus holonomies). Keep the bare real positive body, no incoming W, fixed L,J,L', fixed positive kernel penalty p and admitted signed mass as before. No condition of a globally good U under the posterior is imposed.

First, U#(V) is flat: for a fine plaquette crossing two cell faces its holonomy is exactly the coarse plaquette; with one crossing direction the two transports cancel, and without crossings all links are identity. Each straight length-L fine root-to-root reference transport equals V_b. Flat coarse SU(2) configurations on the periodic torus are gauge-equivalent to constant commuting coarse links: their four fundamental holonomies commute by flatness, lie in a common maximal torus (including central holonomies), and have commuting roots of orders the corresponding periods. The ratio of parallel transports for the given and constant links defines a periodic gauge transformation because their fundamental holonomies agree up to common conjugation. This elementary argument uses the original periodic fine gauge bundle; no trivial holonomy restriction is introduced. By actual kernel gauge covariance and body invariance, the conditional law and plaquette/pin norm estimates transport under the corresponding fine gauge transform fixing the prescribed coarse transformation at roots. Thus we may prove the estimate at constant commuting V, which is invariant under all coarse translations.

For this actual fixed V, omit ONLY the V-independent scalar noise normalizer when computing ratios at different β. Let

    S_V(U,k)=S_W(U)+p ∑_b price(V_b P_b(U,k)^−1),
    Z_V^*(β)=∑_k∫ exp(−β S_V(U,k)) f(U) likelihood(U,k) dU.

The actual normalized ν_V at β is exactly this normalized density. The actual tag likelihood and kernel choices/direction-independent penalty stay fixed when comparing β/2, as do m and f. No normalization is changed in the physical observables.

Take the product Haar ball where every fine positive link is within chord δ=β^(-1/2) of its link in U#(V). Its Haar probability is at least (δ³/24)^(4N_f), by translation of the same balls used in §4. Every fine plaquette then has chord≤4δ by unitary telescoping from its flat reference. The actual straight W_b(U) differs from V_b by at most Lδ. Applying the original all-tag predictor comparison with t_f replaced by 4δ proves

    chord(V_b P_b(U,k)^−1)≤C_pin δ,
    C_pin=L+128R D_0(C_F+1).

This includes both exact minimizing and fallback branches and all likelihoods, not a favorable selected tag. Hence β S_V≤N_f K_pin with K_pin=48+2p C_pin²/L^4 (four positive coarse bonds/site). The exact original sum of likelihoods equals one at each U. The positive Pf bounds used in §4 give

    Z_V^*(β) ≥ L^(−6N_c) gamma^(6N_f) exp(−N_f K_pin)
                       (δ³/24)^(4N_f),
    Z_V^*(β/2) ≤ L^(−6N_c) 10^(6N_f).

With the same fixed m, kernel and tag likelihood, Jensen now gives a true FIXED-V conditional energy bound

    E_{ν_V} S_V / N_f ≤ Ebar_flat(β),
    Ebar_flat(β)=(2/β)[6log(10/gamma)+K_pin+4log24+6logβ].

At constant commuting coarse V the actual conditional law of U and tags is invariant under translations by whole coarse blocks: use signed antiperiodic shifts for the fine/coarse operators and Q as in §4, and the exact kernel translation identities StepData.mass_channel and prediction_channel (YM/Branch/Covariant.lean, identity Signed and translated coarse origin; the tag array is permuted, not resampled). The Wilson action, constant V, noise and whole summed law are preserved. Every individual fine face has translation orbit N_c, and each pin bond of a fixed positive direction likewise. Both contributions to S_V are nonnegative; thus, NOW for this fixed V,

    E_{ν_V} chord(U_face)^2 ≤ 2L^4 Ebar_flat(β),
    E_{ν_V} chord(V_b P_b^-1)^2 ≤ 2L^4 Ebar_flat(β)/p.

Transporting back by the coarse gauge transformation does not change these chord moments. Taking the local maxima exactly as in §4 gives, uniformly over all flat coarse V, for declared geometry and any admissible cell forest,

    σ(V) ≤ min(2, 2[A_LJ sqrt(2 N_P L^4 Ebar_flat(β))
                           + sqrt(16 L^4 Ebar_flat(β)/p)]).

Unlike (9), the supremum over cell roots is outside EACH fixed-V conditional integral; it is justified by the exact coarse translation invariance at a gauge-equivalent constant V. This converges to zero at fixed L,J,L',p>0 and m in the uniform bare mass window. Combining with (3) and §3, for sufficiently large β (explicit sufficient inequality C_RMS times the displayed bound ≤gamma'/4) the **actual Gaussian generated D_out(V)** has next pin gap ≥gamma'/4 for EVERY flat V, uniformly in volume/holonomy within the original period assumptions. This is a genuine pointwise nonempty-domain admission theorem for the bare quadratic coefficient, not just reference gap. It does NOT control general curved V (even local Healthy regions elsewhere may contain rough defects), incoming interacting bodies, the complete generated nonlinear coefficients, varying calendar, mass tuning, higher gauge derivatives or full C15/C16. The flat restriction is not a claim that flat V exhaust physical histories.

## 8. Evidence and next missing supplier

Exact finite control `python3 -I -B verify_local_rms.py`: one uniformly chosen bad site per configuration (global failure probability one, local moment 1/N); exact toy Schur/resolvent average; two-state mixture demonstrating vanishing joint local moment with conditional supremum fixed at one; exact scalar Jensen and Gamma diagnostic. These fixtures are not the actual gauge theory or a proof of conditional uniformity.

`LocalRmsAdmission.lean`: scalar local mixture, perturbation admission, finite-law RMS Cauchy–Schwarz and the finite-law defect/bilinear bridge under explicit per-term moment hypotheses; `lake env lean LocalRmsAdmission.lean` in the Lean 4.36.0/Mathlib v4.36.0 isolated project exited zero. All five `#print axioms` lists contain only propext, Classical.choice, Quot.sound, no sorryAx. This formalizes the scalar/finite-law part, not Haar integration, the full matrix or the physical theorem. The full analytic theorem is not yet formalized against October Lean 4.32.

Independent analytical review accepted the RMS bound and interaction coefficient conversion, requiring actual positivity, deterministic test vectors and complete shifted interaction bound on the actual rough-inclusive domain. Fresh independent scope review also checked actual noise Haar moment, Wilson/Pfaffian entropy/Jensen, thermal block translation, cell CT average and rough obstruction, requiring fixed mass inside temperature comparison and actual β*penalty→∞. Exact-algebra reviewer ran the one-bad-site and conditional-sup negative controls. An independent second analytic pass and fresh-context final review both checked §7 fixed-flat-V partition ratio, constant commuting holonomy gauge, literal mass_channel/prediction_channel/noise_channel tag translation and pointwise moment constants. Fresh review requires not exchanging joint RMS and fixed-V RMS; §2 and §5 use the distinct quantities. These are separate same-family AI reviews, not external refereeing.

Next concrete missing physical supplier: extend §7 from flat V to the actual curved/rough admitted V classes, or prove equivalent weaker direct actual coercivity, with full chart/rough and output/source norms and mass trajectory using the SAME conditional law. (10) is useful actual averaged evidence; it cannot be converted to a uniform pointwise bound by treating the coarse body marginal as a worst-case measure. C15/C16 and the task stay open; no criterion or score change.
