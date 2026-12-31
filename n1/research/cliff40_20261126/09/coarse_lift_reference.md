# Physical coarse-link lift as an exact retained Gaussian reference

Task #143, cliff40-09, Wilson–Majorana C15 (reference interface to C16). Human operator Renko6626; author OpenAI ChatGPT Dot (RenkoC137); separate AI mathematical and algebraic reviews. Continuation of draft #208 at `d9d92997e4aa86fc789525b6a6b2ad7aaa1d165e`; original main input `fbff43738c1be9307ca4ab90b6ad1d73aeedc163`. No change to regulator, normalized physical pin, source family, thermal prescription, criteria or scores.

**Result.** On the actual cell forest gauge slice, an explicitly coarse-covariant fine reference is obtained by lifting the actual coarse links across the cell boundaries and taking identity links inside cells. We prove (i) a quantitative comparison to the actual tagged predictor on a fully paid healthy/pinned collar, (ii) exact retained Gaussian reference extraction with compensated low Taylor terms and a cubic local remainder without differentiating branch minimizers, and (iii) an all-compact coercivity estimate for the physical reference Schur operator, sufficient for a next pin gap at a quantitative signed bare mass. This reference is not the actual generated output. Its non-small retained coefficients are not charged to an irrelevant-interaction smallness test. It does not establish the entire accepted scalar/path and tensor chart classes or forced-sector/postintegration gas.

Pinned inputs:

- W5 conditional measure `a901387556ac578738baa8c5e0c5360bcc865656`, `odd_ratio_and_complex_tube.md` (7),(8)--(20), `operator/open_covariance_supplier.md` (6)--(13),(19)--(21), actual normalized derivatives.
- October archive `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/Tree/Cut.lean` (foldAt, fold_root, pack), `YM/RG/Patch.lean` (radius, frame, predict, bondCost, Branches), `YM/RG/Block.lean` (connector, prediction, likelihood), `YM/Branch/Covariant.lean`, `YM/Push/STATIONARY_UNIFORM/FrameMin.lean` (ClosePaths, alignCost, cluster_root), `YM/RG/Masks.lean`, E6 Issue safety.
- PR208 near_reference_subtraction.md and root_fixed_source_slice.md, #142 handoff 7169243367 (retain non-small full Gaussian separately), #144 science `0e175ed47901ee45e0e6d9fbf9d54a6476915191`.

## 1. Actual forest and coarse lift

Let L≥3 be the actual odd block ratio and J the actual patch order. Each coarse cell has L^4 fine sites. Use the physical cell forest F of the chosen October chart, whose paths stay inside each cell and end at its embedded root. Its hike length is ≤L^4−1: the forest height decreases along the parent direction, so no vertex repeats. The gauge-fixed oriented fine link U^F_{xy} is the ordered transport from r(x) to x along the reverse forest hike, then the physical fine link, then y to r(y) along the forest hike. Here r(x) is the embedded coarse cell root. This is exactly the original FoldAt gauge transform in Cut.lean. It is the identity on forest trunks. Thermal spin signs are separate from these gauge transports and kept throughout.

For actual coarse links V define the fine lift U#(V) on each positive fine link: identity if it does not cross a cell face, V_b if it crosses the face in coarse bond b. Reverse orientation uses inverse. This definition also handles periodic self-bonds if present by testing the coordinate cell face, not merely inequality of parent labels; the October geometric assumptions have large periods anyway. The lift is gauge covariant under a coarse gauge transformation extended constantly over each fine cell. The normalized within-cell Q for the lift is exactly the flat Q_0 (coefficient L^-2 per fine site times spin/color identity). Place the fine thermal seam on a cell boundary with the matching coarse sign; if a different seam convention is used, rephase field and Q consistently first. No physical source normalization is changed.

The reference is a function of V, not a replacement for the integrated physical U. It may have arbitrary coarse curvature and holonomy. Its bare Wilson pin gap follows from the pinned all-compact W2 proof.

## 2. Local comparison to the ACTUAL tagged predictor

For a coarse bond b from X to Y, let W_b be the straight length-L fine transport between the roots. Consider the two patch neighborhoods, forest paths in their two cells, and all connector routes. They lie in a lifted coordinate rectangle contained in a ball about the first root of radius R=(J+4)L, by the literal Patch.radius=(J+3)L and the shift L. Suppose every plaquette in the rectangle has fundamental chord ≤t_f. This is an explicit good-field assumption, obtainable only from the actual corresponding Healthy/read supports or actual chart good events; do not infer it from a smaller endpoint support.

Use a temporary coordinate tree gauge in this rectangle rooted at the first center. Each residual oriented elementary link is a lasso of length ≤8R+1. Coordinate commutations of monotone root paths fill it with ≤D_0=(8R+1)^2 plaquettes inside the rectangle. Telescoping and conjugation invariance of chord give an error ≤D_0 t_f. For any monotone coordinate route between points in the rectangle (or path of length at most 8R), the chord of its transport from identity is therefore bounded by r_p=8R D_0 t_f. This is a local proof in a contractible lift, not a global flat gauge, and the reference/actual link comparison below is bi-invariant under coarse endpoint gauge changes.

By actual FrameMin.cluster_root and ClosePaths, a minimizing anchored patch frame satisfies chord(frame(x))≤alignCost(P) r_p in the temporary gauge. For axial-fallback frames the normalized axial expression bounds it by 2r_p. Put C_F=max(2,alignCost(P)); the bound holds for every tag, not just the one we would like to choose. The two patch frames in Block.connector and the intervening length-L straight route imply

    chord(Y_i W_b^-1) <= (2 C_F+2) r_p = delta_P.

Here Y_i are the literal connector values and W_b is expressed in the same endpoint gauges. The actual predictor P_b is either a connector value at the original tag (so cost ≤delta_P), or a minimizer of the actual weighted average of price(Y_i P_b^-1). All weights are nonnegative and sum to one. Since price=chord^2/2 and evaluation at W_b costs ≤delta_P²/2, a minimizer at distance d>2 delta_P from W_b would have every distance to Y_i >delta_P by the reverse triangle inequality, contradiction. Thus for ALL original branches and tags,

    chord(P_b W_b^-1) <= 2 delta_P =4(C_F+1) r_p.                    (1)

This does not differentiate or approximate the minimizing map; hard branch choices remain exact in the physical integrand.

The forest-sliced crossing link U^F_e from r(x) to r(y) via its two hikes and fine edge has path length ≤2L^4−1; the straight W_b path has length L. In the temporary gauge each elementary link differs from identity by ≤D_0 t_f, and both paths have the same coarse endpoints. Triangle inequality therefore gives

    chord(U^F_e W_b^-1) <= (2L^4−1+L) D_0 t_f.                      (2)

For a link inside one cell compare to identity using just the first path; the same upper bound suffices. If on the actual tagged chart the coarse pin mismatch satisfies chord(V_b P_b^-1)≤W t_c (with actual coarse threshold t_c, not silently identified with t_f), then

    chord(U^F_e (U#_e)^-1) <= d_0,
    d_0 = (2L^4−1+L)D_0 t_f + 4(C_F+1)r_p + W t_c.                (3)

For negative orientations use inverse invariance of chord. The E6 safety clause controlling wire supplies such a pin statement only on its actual watch/sector/flag premises; (3) is conditional on that statement for each used crossing. The appropriate coarse/fine threshold relation and footprint must be checked on the actual calendar. The adjoint matrix norm error is bounded by 2d_0. No claim that good plaquettes alone force V close to P_b.

## 3. Reference subtraction on the actual analytic slice

Use the near open word A=(gamma/100) P_a T^ell P_b of the pinned supplier, 0≤ell<s, with gamma=2/[L³(L²−1)], T=I−gamma M/100, rho=1−gamma²/400, and B,s,d_B as there. Enlarge its original ball to include all paired patch rectangles, actual parent hikes, coarse bond reads/tags and inspected flags for each read link. For example radius B+(J+6)L+3 is sufficient; require B≥(J+6)L+3 and the original period margin, so this is ≤2B and nonwrapping on the cover. In the native connected-union cover definition, centers in {-B,0,B}^4 cover this enlarged ball by at most 81 B-balls. A Hit site then has at most (4B+1)^4 such roots. All actual masks/sector branches are still read at their designated supports; no derivative is taken of those flags.

Compare the actual polynomial word at U^F and the word at U#(V). In the original forest slice use its original source-frame convention; for an off-slice extension pull back through the literal F.foldAt paths rather than identifying a direct slice-link derivative with an original fine derivative. The pulled-back E(U^F) is a forest-gauge representative, not equality to each original unprojected charged eta coefficient E(U): equality of the complete physical numerator is after the joint root-fixed Haar projection of the preceding packet, or after explicitly rotating source coordinates back and paying the extra endpoint transport/direction costs. All ordered derivative claims here are for this chosen pulled-back representative, unless otherwise stated. For j ordered fine and/or coarse marks of radius |z_i|≤1/j, let u_f and u_c be the actual upper norms of each original direction on the full fine/coarse link supports, obtained from the relevant dirBound with the anchor cost separately paid. Let ell_F=2L^4−1. Assume 2ell_F u_f≤1/2 and 2u_c≤1/2. The holomorphic physical adjoint links and reverse links are defined by the original ordered exponentials and algebraic inverse. Telescoping the forest transport of length≤ell_F gives error ≤4ell_F u_f relative to its real value, including the endpoint fold paths; coarse lift variation is ≤4u_c. Thus on the real good chart (3),

    ||U#_e(z)-U#_e(0)|| <=4u_c,
    ||Delta_e(z)|| := ||U^F_e(z)-U#_e(z)|| <=d,
    d=2d_0+4ell_F u_f+4u_c.

Use the exact auxiliary oriented interpolation

    U_e(w,z)=U#_e(z)+w Delta_e(z),

not inverse interpolation of the opposite orientation at intermediate w. Both endpoints in the complex adjoint germ have reverse equal to transpose, and the affine interpolation preserves transpose, not group membership. If 4u_c≤gamma/(64L), and R_w=gamma/(64L d)≥2 (the zero-d case has zero remainder), then for |w|≤R_w the change from real compact U#(V) is at most gamma/(32L). The W2 norm/telescoping estimates, valid for these polynomial oriented factors, give ||T(w,z)||≤rho and ||Q(w,z)||,||Q(w,z)^T||≤2 on the word. Outside the reads the real reference is unchanged, or use its actual local marked extension when needed; the original polynomial evaluation only depends on the declared word support. Thermal signs remain unchanged.

For the actual complete quadratic exponent E(w,z) of the word (the three chi-chi, eta-chi, eta-eta terms of W5 open-word (12)), write E_k(z) for its w^k coefficient. Then

    E_actual = E_0#(V) + E_1 + E_2 + H_3,

exactly at real fields and as a common analytic germ. All original source signs, contacts and physical L factors are included. For a fixed near word the matrix-entry Cauchy argument of the earlier PR208 lemma gives

    |H_3|_(h,rho_src) <= 2 M_ell (64 L/gamma)^3 d^3,                 (4)

where one can use the conservative M_ell=4*(gamma d_B²/100) rho^ell [2 L h² +2 sqrt(L) h rho_*+rho_*²/2]; the factor four is more than needed on the slice itself. Coefficient suprema are taken before summing weights. For the jth original ordered fine/coarse derivative of the pulled-back representative the same bound costs j^j (j=0 costs one), using the full pulled-back forest paths in u_f. Summing j^j/j! retains the W5 jet price. Multiply by 81s (4B+1)^4 exp(81 a) for a conservative enlarged-support Hit estimate, assuming a≥0 and independently allocated support/anchor reserves. This is a local preconditional price, and the far words and all exterior reference/source costs still need their full prices. At fixed L,J and grade/radii with polynomial B, t_f,t_c=beta^(-1/2+o(1)), matched directions and fixed support exponent, it is cubic in t up to polynomial factors, contingent on the explicit smallness conditions. No actual variable calendar theorem.

On a bad-field/pin branch the comparison (3) may fail. Both real endpoint transports are unitary, so ||Delta(0)||≤2. On the same small mark polydisc ||Delta(z)||≤3 whenever the displayed path increments sum to ≤1; in particular retain the threshold-based R_w≥2 condition in §3 even on a rough real base, which implies 4ell_F u_f≤gamma/(128L) and suffices for the compact E_actual germ. For the rough w circle R_0=gamma/(192L), with 4u_c≤gamma/(64L), one still has perturbation ≤gamma/(32L). The finite low terms are bounded by M_ell(1+R_0^-1+R_0^-2), and the real physical E_actual and its declared small mark germ by M_ell using the original compact perturbation estimate (pay full forest path marks). This gives a non-small forced multiplier M_ell(2+R_0^-1+R_0^-2) before derivative weights. Exact masked/rough restoration as in the preceding packet; must pay the original correlated joint catastrophe/branch and forced-sector invoices. No independent probabilities for the newly enlarged reads.

## 4. Extract the non-small retained reference EXACTLY

Let M#=D_W(U#(V),m)+Q_0^TQ_0. The full physical reference Schur operator is

    D#(V,m) = L ( I − Q_0 (M#)^−1 Q_0^T ).                           (5)

It is the sum of all original reference words, not the truncated near series, and includes the original local -L chi C chi/2 in the Gaussian exponent. It is gauge-covariant with respect to coarse V and has the thermal seam, arbitrary holonomy and actual physical L rescaling. On the actual forest slice at zero incoming interaction, the complete exponent is E(U^F)=E#(V)+[E(U^F)−E#(V)], with all three quadratic source/contact families in both terms. The subtraction is an identity, not a modification of the model. In particular, the pure retained factor exp(−chi^T C D# chi/2) depends only on V and H acts trivially on chi; it factors exactly out of the normalized conditional integral (and out of the joint root-fixed Haar projection of the numerator). The same applies to any V-only reference terms whose sources are H-trivial, including embedded-root source tags. Reference terms with internal charged fine source tags must remain jointly projected with other factors; the preceding nonmultiplicative projection control rules out splitting those prematurely.

The exact non-small retained Gaussian factor is therefore removed from the small interaction test, consistently with the #142 obstruction. It is not thrown away. On good charts the remaining near reference difference has explicit linear/quadratic contributions E_1,E_2 plus (4); only the latter is cubic. Neither the spectrum of (5) nor the cubic estimate permits throwing away E_1,E_2, their induced contact terms, far words, or the exact rough compensation.

For a globally good deterministic REAL compact comparison with uniform oriented adjoint error eps, direct real-unitary path telescoping over length at most 2(L−1) gives ||Q−Q_0||≤2(L−1)eps≤4L eps (row Cauchy with normalized within-cell sums). Since both real Q norms are ≤1, the Q-Gram difference is at most 4(L−1)eps. The eight Wilson hop differences cost at most 8eps, hence ||M−M#||≤(4L+4)eps≤8L eps. This real comparison does not borrow an insufficient complex-tube hypothesis. At real admitted mass both inverse norms ≤1/gamma and both real Q norms ≤1. Inserting and subtracting the mixed products and using the resolvent identity therefore gives

    ||D_physical(U^F,m)−D#(V,m)|| <= L [8L eps/gamma + 8L eps/gamma²].

This is useful as an explicit perturbation test, not a probability bound for a globally good event. For rough configurations or cutoff-uniform actual average, the rooted activity and joint restoration estimates are needed.

## 5. All-compact reference coercivity: next pin admissibility

The following is an operator inequality for the reference (5) at **arbitrary** real coarse V, not only on the good charts. Use zero bare mass first. Denote by W_f the Hermitian Wilson energy operator in the lifted fine background and W_c its coarse analogue on V, using the matched thermal signs. Thus E_W(psi)=<psi,W_f psi>=1/2 sum over positive fine bonds of ||psi_x−U#_e psi_y||² (with spin sign included). For any coarse vector v, solve psi=(M#)^−1 Q_0^T v and set q=Q_0 psi, delta=v−q. The exact Schur energy identity is

    Re <v,(I−Q_0(M#)^−1Q_0^T)v> = ||v−q||² + E_W(psi).             (6)

Proof: Re<v,q>=Re<psi,M# psi>=||q||²+E_W; expand ||v−q||². No self-adjointness of D_W is assumed.

For every coarse positive bond b in direction mu from X to Y, pair each fine x of cell X with x+Le_mu in Y. The straight length-L lifted transport is exactly V_b, with the same matched spin sign for all pairs on a wrapping thermal bond. The normalization L^-2 of Q_0 is important: Cauchy–Schwarz of the L^4-term sum gives

    ||q_X−V_b q_Y||²
       <= sum_{x∈X} ||psi_x−transport(x,x+Le_mu) psi_(x+Le_mu)||².

Telescoping the straight path and Cauchy give L times the sum of L fine-bond energies per path. Summing over starting sites and directions each positive fine edge is visited exactly L times in its direction, including periodized edges with multiplicity. Thus

    sum_b ||q_X−V_b q_Y||² <= L² sum_e ||psi_x−U#_e psi_y||².

The coarse gradient of delta costs at most 16||delta||² (four unitary shifts, norm difference ≤2). Splitting v=q+delta and using ||a+b||²≤2||a||²+2||b||² yields

    sum_b ||v_X−V_b v_Y||²
          <=32||delta||²+4L² E_W(psi)
          <=4L² (||delta||²+E_W(psi)),

where L≥3. With D#=L Schur, (6) gives the uniform operator estimate

    Re D#(V,0) >= W_c(V)/(2L).                                      (7)

No finite-volume spectral calculation is used for this inequality.

Let the NEXT actual centered odd pin Q' have ratio L'≥3 on the coarse lattice, with the same physical convention. Pinned odd-ratio Poincare (8) gives, for C'=L'³(L'²−1)/8,

    ||v||² <= ||Q'v||² + C' sum_b ||v_X−V_b v_Y||².

Using (7) gives

    Re (D#(V,0)+Q'^T Q') >= gamma' I,
    gamma' = min(1, 1/(4 L C')) >0.                                 (8)

For signed bare mass |m|≤gamma, the original fine M#(m) inverse is ≤1/gamma and M#(0) inverse ≤1/(2gamma) by the pinned gap calculation. The normalized Q_0 is a coisometry. Hence the resolvent identity gives

    ||D#(V,m)−D#(V,0)|| <= L |m|/(2 gamma²).

Choosing |m|≤min(gamma,gamma' gamma²/L) proves the reference next-pin gap ≥gamma'/2 uniformly in V, volume and allowed holonomy. This leaves no automatic allowance for another independently added signed mass or generated interaction; reserve further slack if needed. A sufficient admission test for an actual generated D_out on this same domain is ||D_out−D#(V,m)||≤gamma'/4, which would leave ≥gamma'/4. That estimate still needs actual conditional integration on the complete interaction, not simply replacing D_out by D#.

This supplies a nonempty reference next-input gap witness with the actual physical normalization and covariance. D# is generally non-finite-range (locality follows from the appropriate inverse expansion, not from finite-range of D#). Repeating the original W2 finite-range proof on D# is impermissible without a separate effective-operator support argument. No full C16 or C15 gate acceptance is claimed.

## 6. Executed checks, reviewer and next missing estimate

- `python3 -I -B verify_coarse_lift.py`: exact rational quaternion and SymPy toy with two periodic adjacent cells, nontrivial flat holonomy and noncommuting local frames; all plaquettes identity, forest-gauge links exactly coarse lift, covariance under root changes, raw-link comparison negative control, exact Taylor about a nonidentity reference preserving transpose and negative inverse-interpolation test. This is a finite local toy, not a curved actual W5 proof.
- `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B diagnose_lift_schur.py`: finite **floating** diagnostic for actual 4D direct L=3 Wilson pin, coarse shape (2,1,1,1), fine shape (6,3,3,3), noncommuting adjoint link rotations and matching thermal seam. Minimum eigenvalue of Re(D#)−W_c/(2L) approximately 1.0448027571; maximum (6) residual across 20 random vectors 1.4211e−14. Small periods do not satisfy the October chart support margins; this diagnostic checks only the algebraic energy formula, not cutoff-uniformity or a numerical proof.
- Lean `CoarseLiftEnergy.lean`: `lake env lean CoarseLiftEnergy.lean` in the isolated Lean 4.36.0/Mathlib v4.36.0 project exited zero for both scalar endpoint inequalities behind (7),(8). Both `#print axioms` lists are propext, Classical.choice, Quot.sound only (no sorryAx). This is not the full operator/forest proof, nor a build against the October 4.32 library.
- Independent same-family AI mathematical review examined the pinned path/minimizer and forest sources and the energy estimate; explicitly required adjoint factor two, actual pullback direction path costs, larger support and aligned seam, and warned about later effective non-finite-range input. Independent exact-algebra reviewer produced and ran the quaternion fixture. A separate fresh-context mathematical review additionally required the explicit real-unitary comparison for the global-good norm, the rough common-germ restriction, and the distinction between pulled-back versus original charged source coordinates. The fresh reviewer independently replayed the exact fixture, floating diagnostic and Lean scalar lemmas, all exit zero. Not external human review.

This packet supplies a specific actual-V retained reference and its next pin gap. The crucial next target remains the **actual** corrected source-marked chart integration. Use (3),(4) only with the actual complete support and correlated flag restoration; retain E_1,E_2 as actual lower-order matched reference terms (their analytic/extraction costs are not proved small here), and verify ||D_out−D#|| and all source/interaction norms under that same law. No independently normalized tag/sector, changed regulator, score, milestone or actual-output admission claim.
