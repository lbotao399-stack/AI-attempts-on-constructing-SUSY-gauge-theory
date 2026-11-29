# Obstruction to the literal modified-body Rep/Intake: the actual centered pin breaks full fine translations

Task #143 (cliff40-09), Wilson–Majorana C15, unchanged source family and physical normalization. Human operator Renko6626; OpenAI ChatGPT Dot (RenkoC137); independent analytic review. Base fbff43738c1be9307ca4ab90b6ad1d73aeedc163, continuation cc9de6c00aef9ceda0131fc330165999f68d8f66. No edit to regulator, acceptance, criteria, scores or other task files.

**Result.** The literal unchanged October scalar Rep.Lawful/Intake route for the entire modified scalar body rho_k f_k is impossible uniformly over the actual bare signed mass window. For every permitted odd ratio L≥3, arbitrarily large compatible periods, and arbitrarily small strictly Healthy noncentral link perturbations, there is an explicit positive rational mass in the stated window for which two translated physical fine fields have distinct modified densities. This is an actual bare first-step witness with all twelve components and the centered pin, not a finite-dimensional replacement model. It rules out an exact unchanged lawful Rep for that body and even equality of the same-kernel normalized law with such a Rep. It does not disprove an extended marked chart construction with f outside the scalar Rep, a separately proved direct mixing theorem, or invariance at every isolated mass including m=0.

## 1. Literal source symmetry, not a choice of expansion

Use the actual October archive yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464.

- YM/RG/Activities.lean: Activities.Valid.moves is `∀ s b, Nonempty (A.Moves s b)`, for every Signed s and *every fine site* b. Moves transport regular and forced labels, supports, inventories, extra tests, and values.
- YM/RG/History.lean: Rep.eval = exp(Rep.exponent) * Activities.gas, where the exponent includes scalar path channels and regular terms. Rep.Lawful includes Activities.Valid.
- YM/Push/LOCAL_SPLITTING/Transport.lean: `YM.Push.Local.eval_pull (m : R.activities.Moves s b) (U)` is the already proved exact theorem `R.eval (pull s b U) = R.eval U`. Its proof reindexes both the path channels and the exact forced flag coverage; no additional regularity conjecture is needed.
- YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Intake.lean: the original Intake has cap requiring R.Lawful. Thus Target.issue cannot construct an unchanged literal modified-body Intake when the equality to R.eval contradicts the above necessary symmetry.
- Calendar.BlockControl and the actual StepData block symmetry compare simultaneous translations by **embedded coarse** shifts, not arbitrary fine shifts at a fixed embedding.

Take s=1 and arbitrary b. Every lawful Rep.eval is therefore invariant under all fine translations. This remains true if it has infinitely many nonzero labels, all original masks, and every legitimate low-order path channel. No affine/quadratic extraction or increase of regular budget can change this consequence of the API.

The W5 continuation (a901387556ac578738baa8c5e0c5360bcc865656, conditional_measure/CONTINUE.md) explicitly warns that literal full Signed/unit-translation Moves is not automatic. This note proves a concrete obstruction rather than leaving that warning as a missing estimate.

## 2. Actual bare body and two translated fields

Use W5 odd_ratio_and_complex_tube.md (7),(10)-(13) at the same pin, and recovery note 15_majorana_block.md, for the actual centered all-shortest Q and ratio L. Write N_f,N_c for numbers of sites, N=12N_f, and

    M(U,m)=m I + A(U),  A(U)=D_W(U,0)+Q_U^T Q_U,
    f_m(U)=L^(-6 N_c) Pf(C_f M(U,m))/Pf(C_f).

On compact fields in |m|≤γ=2/[L³(L²−1)] this Pf ratio is strictly positive by the actual pinned proof, including thermal spin seam. The original incoming pure Wilson body rho(U)=exp(-β S_W(U)) is positive continuous and fine-translation invariant in the spatial directions. No incoming fermionic interaction is needed for the example.

Take a centered coarse cell with root o, away from the thermal seam, and let h=(L−1)/2≥1. At U_in set every link to identity except the positive fine link o→o+e1, where e1 and e2 are different spatial axes. Put on that link the fundamental unit quaternion u=(a,0,0,b) with

    a=(n²−1)/(n²+1), b=2n/(n²+1), n≥2 an integer.

Thus a²+b²=1, b>0, Ad(u)=R is the rotation with two-plane matrix [[a²−b²,-2ab],[2ab,a²−b²]] and fixed third axis. With the literal pull translation in Transport.lean, translate the nonidentity feature by h e1 (choose translation parameter -h e1). U_cross now has its single nontrivial link from o+h e1 to o+(h+1)e1, crossing the centered-cell boundary. The embedding/partition into centered cells stays fixed, as it must for the actual physical kernel. Only a spatial translation is used, so no antiperiodic seam issue.

All sufficiently large original period/patch assumptions admit these constructions. The changed link lies inside an embedded cell in the first case and crosses to the next one in the second; shortest within-cell paths never cross a cell boundary. Every altered plaquette is u or u^-1 (other plaquettes are identity). Its chord is 2/sqrt(n²+1), tending to zero. For any positive actual Healthy threshold choose n sufficiently large to make the entire configuration strictly all-good, and also fit any prescribed small compact link tube. The counterexample does not rely on rough fields or removed physical configurations.

## 3. Exact trace deficit of the actual pin

The physical Q_U row block from fine site x in cell X to its root is L^-2 times the average of all monotone shortest spin/color transports within that cell. The spin part is identity (or an identical scalar thermal rephasing, norm-preserving). On U_cross all those paths avoid the changed link. Thus Q_cross has its flat squared Frobenius norm

    tr(Q_cross^T Q_cross)=12 N_c.

For U_in each affected path uses the changed edge at most once. At each endpoint x, let p_x be the fraction of paths that use it; the average color matrix is (1−p_x)I + p_x R, or the corresponding inverse depending on transport direction. Both R and inverse give the same deficit. For x with positive e1 displacement, p_x=x1 / |x-o|_1; otherwise p_x=0. The different possible orders of directed coordinate steps have equal weight, exactly the raw all-shortest-path mean.

For any two equal-Frobenius-norm real matrices A,B and p∈[0,1],

    ||(1−p)A+pB||_F² = ||A||_F² − p(1−p)||A−B||_F².

All endpoint blocks therefore have squared norm no greater than the flat one. In particular the endpoint x=o+e1+e2 has exactly two shortest paths; only one reads the changed link, so its color average is (I+R)/2 (or (I+R^-1)/2). Its squared Frobenius norm is 3−2b² rather than 3. The squared spin factor is four and squared normalization L^-4. Only the one internal cell is affected, hence the actual deficit Δ obeys

    0 < 8 b²/L⁴ ≤ Δ := tr(Q_cross^TQ_cross)−tr(Q_in^TQ_in) ≤ 12.

In fact Δ=(4/L⁴)||R−I||_F² sum_x p_x(1−p_x); the lower bound uses just the single endpoint. The trace formula is exact on the original fine spin/color index set, because trace(Q^T Q) is the sum of squares of all those real blocks. No assumption of coisometry of curved Q. The Wilson diagonal trace is independent of the links: all hopping terms are off diagonal at the stated periods and the mass-independent onsite term is fixed. Consequently

    tr A(U_in)−tr A(U_cross)=−Δ ≠ 0.

The signed mass determinants det(mI+A(U_in)) and det(mI+A(U_cross)) are monic degree-N polynomials with coefficient of m^(N−1) equal to trace(A). The difference is nonzero at degree N−1. It has only finitely many roots, so in every nonempty real open subinterval of the admitted mass window there is a mass distinguishing the actual determinants (indeed all but finitely many). By positive Pfaffian and Pf²=det with the same fixed C_f denominator, their actual f_m(U) values differ.

## 4. Explicit exact mass witness, not a genericity claim alone

For the displayed rational quaternion, an explicit small positive mass works at every sufficiently large compatible period, independent of computing any determinant. Choose a standard Euclidean spin representation whose gamma matrices have entries in Z[i] (0,±1,±i); the exact canonical Clifford matrices are replayed in the companion verifier. An equivalent original four-dimensional irreducible gamma representation is spin-similar; Q_U is spin-trivial, and the fixed thermal seam sign is scalar, so this does not change determinant or trace. The rational rotations have denominators dividing (n²+1)². Each monotone path uses the changed edge at most once and the number of paths is a multinomial dividing (2L−2)!.

Define integers

    Qd = L² (2L−2)! (n²+1)²,  D=2 Qd²,
    q0=12D+L³(L²−1)+1,
    m0=1/(D q0).

All entries of D A(U_in), D A(U_cross) are Gaussian integers: Q color blocks have denominator dividing Qd, their Gram divides Qd², and the Wilson spin projectors have denominator two. Therefore the polynomial

    F(z)=det(zI+D A(U_in))−det(zI+D A(U_cross))

has Gaussian-integer coefficients, degree N−1, and top coefficient k=−DΔ is a nonzero *real integer* with |k|≤12D. If F(1/q0)=0, multiplication by q0^(N−1) shows k is divisible by q0 in the Gaussian integers, and thus (since k is real) in the integers. But q0>|k|, a contradiction. So F(1/q0)≠0, which is exactly inequality of the two original determinants at m=m0. Here 0<m0<γ, and q0 can be replaced by any larger positive integer to obtain arbitrarily small positive witnesses. This statement is uniform in all compatible sufficiently large periods: D and q0 depend on L,n, not on N_f. It does not claim the actual tuned interacting mass takes these values.

The mass window itself was not enlarged or changed. The gauge field u and its translated version are genuine SU(2) configurations, not arbitrary polynomial link interpolations. The finite verifier below checks the exact trace deficit and denominator arithmetic at L=3,5,7 and n=2,7,100; the argument by characteristic-polynomial trace is the general proof for all admitted L, not an extrapolation from those cases.

## 5. Impossibility of unchanged scalar Rep or same-kernel normalized-law replacement

At the witness,

    rho(U_in)=rho(U_cross)>0,
    rho(U_in)f_m(U_in) ≠ rho(U_cross)f_m(U_cross).

Were a lawful October Rep exactly equal to this modified rho f_m, `eval_pull` forces equality at those translated fields, contradiction. This holds even if Rep has different vacuum constants, path channels, regular/forced labels or any budget sizes allowed by its unchanged interface.

It is not sufficient to say that only normalized conditional law matters. At each fixed V the actual gauge kernel K^g(U,V) is strictly positive: original site and bond tag masses are nonnegative and sum to one (StepData.chosen), and every noise factor is positive. Suppose there were instead a lawful invariant R with equality of fixed-V conditional probability measures using the same kernel and normalized densities

    K^g(U,V) rho(U)f_m(U)/Z(V) = K^g(U,V) R.eval(U)/Z_R(V).

Both scalar normalizers must be positive for that probability interpretation. Equality of measures implies equality of the Haar densities almost everywhere. Cancel the strictly positive kernel, obtaining rho f_m = [Z/Z_R] R.eval almost everywhere. Since translation preserves probability Haar and R.eval is invariant, this forces the continuous rho f_m to be invariant almost everywhere. Its difference under translation is continuous on the compact group product, and every nonempty open set has positive product Haar mass; hence invariance would be everywhere, contradicting the exact witness. This is a counterexample to the actual same-law replacement, not only to pointwise conventions on zero-measure fibers. No tagged coarse branch or denominator response can fix that obstruction by a scalar normalization.

## 6. Consequences for #143, and the bounded alternative route

This is a **rigorous obstruction to the direct literal modified-body Rep/Intake strategy** of W5 CONTINUE. Its universal bare-window assertion is false under the actual hypotheses, already all-good. It is *not* a counterexample to the broader goal of exact source-stable chart activity construction by an additional marked non-invariant density factor, or direct same-measure connected cumulants. No modification of frozen criteria is proposed. In particular the broader task #143 remains open unless the original criterion is explicitly narrowed to the now disproved strategy. An actual subgroup extension (translation of whole cells and compatible thermal Signed group) would need proof of its own E6/Intake invoices, or a separate approved interface; simply asserting that the October `moves` quantifier meant embedded coarse shifts is incorrect.

A viable precise next route is to retain the original lawful pure-gauge R.eval=rho, and insert the full positive fermion multiplier as a separate scalar marked payload with fixed cell-dependent label supports, together with original source and score atoms. The previous #208 `turn_charge` transfer can keep such a factor in the integrand; doing so does not yet buy its quantitative price. The following source audit clarifies what exact bridge would need to do.

- October Shore.lean Coat.shore_tangible, Beaches.lean shoreside, Buoy.lean seat/ticket transport each bounded measurable coefficient through actual coordinate split, Haar/chart changes, dummy variables and swept Gaussian density via Fubini. Multiply by the same physical U,V,tag coefficient before the change; no extra source-dependent Jacobian. BridgeL.perK rejects failed approvals as the scalar integrand is zero there. This avoids changing the original scalar body or hard flags by claiming a non-invariant payload is a lawful Regular/Forced atom.
- At fixed real base V, the actual ordered noise ratio exp(log Noise(U,tag,V(z))−log Noise(U,tag,V)) is a product of original bond-local factors, where Noise is ONLY the strictly positive normalized noise, using the fixed tag predictor. The original likelihood stays unchanged, including zero-mass tags; no logarithm or division of a zero likelihood is taken. Keep hard flags of the real base chart; derivatives are coefficient extractions from this exact payload, not derivatives of indicators. Denominator is the same marked scalar integral at zero odd sources. Fixed-base identities do not imply each individual integrated activity is analytic when changing the base chart; this needs its own compensation.
- Actual `Matter.real_push` in Density.lean, with Manifesto.lean ejections, has global **covers** (exact compulsory flag coverage) in addition to joints. Original old body molecule legality/packet addresses and branch factors must be preserved. Add marked elementary atoms, then merge old body molecules and selected marks by overlap of *enlarged primitive support*, using Borough.inherits/quarters and Village.same_cov on the swept Gaussian podium. Fairground.rides/red_carpet gives disjoint complete-support factorization across Haar, swept Gaussian and uniform tag primitives, not independence of the posterior. Component coefficient integrals are obtained by coefficientwise Fubini with full finite-product integrability and, for countable labels, absolute domination; the marker itself must be transported using the same global/local roster data. This regrouping is exact only once the actual inserted source and body factors satisfy these precise support and integrability statements.
- In rough V, even that regrouping produces a **coverage-restricted** compatible gas; do not call it the plain gas of #144 (2). Introduce one commuting squarefree flag variable y_lambda per actual output flag and attach the roster monomial to each enlarged component. Coefficient of the product of all actual flags in the compatible gas enforces the exact coverage (disjoint original compulsory supports prevent repeats). Equivalently inclusion-exclusion over allowed flag sets gives the restricted gas. The conditional source response is the ratio of such coefficient-extracted gases, *not* the coefficient of a plain Mayer log. Signed restoration/local compensated prices are additional work. On all-good V the restriction disappears, but the fixed-embedding Pf multiplier still breaks literal Moves.

The potential route through a separate scalar f insertion, true primitive source locality, full joint forced restoration and #144 Hit budgets is therefore not a relabeling of the false literal Rep strategy. The exact mathematical obstruction narrows the required interface. No connected estimate or task completion is inferred from it.

## 7. Reproducibility and signed scope review

Actual local commands (from task source directory; Lean audit project uses the relative file path):

- `python3 -I -B verify_translation_obstruction.py`, SymPy 1.14.0, exit 0. Exact rational path counts and Gram deficits at all nine (L,n) combinations, all path-average denominator certificates, explicit leading integer and q0 nondivisibility, true signed bare-window rational m0; exact Gaussian-integer chiral gamma matrices and all sixteen Clifford anticommutator tests. For L=3,n=100 the exact Δ=21760000/24304860243, k=−835751125155840000; q0=11201919647891190879961. These finite checks do not replace the general proof of §§2–4.
- `lake env lean TranslationObstruction.lean`, Lean 4.36.0 and Mathlib v4.36.0 commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; exit 0. Ten declarations: path_mean_square, path_mean_deficit, path_mean_strict, trace_gram_sq, pencil_ne_charpoly, pencil_finite_coincidence, pencil_witness, normalized_law_obstruction, rational_denominator_excludes, normalized_law_ae_obstruction. All `#print axioms` reports only propext, Classical.choice, Quot.sound, no sorryAx. The actual determinant-pencil argument uses Mathlib's finite-dimensional matrix characteristic-polynomial and root theorem, not an assumed polynomial contrast. The last theorem proves the continuous full-support measure version of §5 from the a.e. normalized density equality, positive kernel and quasi-measure-preserving translation. The rational-root lemma uses the real coefficient part of the Gaussian-integer polynomial. The source-pinned geometry and transfer of these abstract theorems to the October physical path constructor remain written analytic proofs; this is not a new full October Lean 4.32.0 build.
- Independent OpenAI ChatGPT Dot analytic reviewer /root/proof_audit derived the trace obstruction independently and read the actual Transport.eval_pull statement. It verified the arbitrarily small rational quaternion, full spin trace and path defect, rational denominator argument, explicit volume-independent mass witness, thermal direction, and normalized-law a.e. argument. PASS; correction of scope explicitly excludes claims at every isolated mass and the separate marked insertion path.
- Independent OpenAI ChatGPT Dot scope reviewer /root/fresh_scope_audit audited §§1–6 against original W5 and October Activities.Valid.moves, History.Lawful, Transport.eval_pull and Intake.cap; also traced actual primitive chart integration declarations and global forced-coverage condition. PASS for the scoped contradiction and bounded alternative. Required correction integrated: mark using strictly positive noise ratio only, since a tag likelihood may vanish. Independently reran exact Python and Lean.
- Independent OpenAI ChatGPT Dot /root/counterexample analyzed the non-small gauge-covariant source/reference and raw score obstacles; independently identified the fixed-base original noise ratio and overlap-component factorization route under actual primitive-locality and integrability hypotheses. Its conclusion likewise excludes a general counterexample to the source-stable construction itself.

These are independent same-model-family AI reviews, not human refereeing. The literal modified-body symmetry route is ruled out; the actual marked scalar tilt with ordinary-gas rough restoration and joint quantitative supplier remains unresolved, so task #143 and C15 remain open and unchanged.
