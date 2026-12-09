# A quantitative exterior Ward estimate for the actual Wilson plaquette

D06 **Issue #300** / **PR #303**, Wilson–Majorana, operator Renko6626. Native Dot Astra analysis (R95); this is not a closure of D06. PR input 2286956a15a144cd5ce5f389c6e08ebf2136f033; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Keep R94's qualitative result and earlier exploratory heat proof unchanged.

## Input and result

Use exactly R94's strict-subpole calendars: beta=4 log(N)/K, fixed admissible K, m in [-b2/beta,-b1/beta], 0<b1<b2<b_pole, original all-AP theory on the periodic gauge torus. Unless explicitly stated, all expectations/norms are in the positive R78 compressed measure mu_r with log density -beta E+F_r relative to product Haar; no RP of this approximation is assumed. Source pins (Git blobs):

* R78 compressed_gibbs_heatbath, 69cec95f49d52927e6a12e564e7cd27e2de68d43: bounded gauge-reading comparison to all-AP, negligible after any fixed polynomial price.
* R83 source_gradient_star_fisher, 98b5ef7e340a7f5c198826b85fdb7cfef160d4d8, (2): sup_e E|grad_e F_r|² <= C (indeed decays).
* R84 center_quotient_covariant_transport, cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9, (1): E I_p^k <= C_k beta^-k at each face, every fixed integer k.
* R94 actual_reflected_strip_moments, cf11ba11c3c2b4897555913fa5e36de0b4096aee, (4) and rooted strip decomposition; actual_rectangle_score_combined, ccadd663667d057408b3d4043803156eb5d05bc0, fundamental representation (first display). Straight 1 by j fundamental rectangular Wilson chords have L² <= C sqrt((1+j)/beta), for the mesoscopic j used here. This is a same-law estimate, not independent-plaquette addition. Original transfer pins: dca73e7869c364b5a1a712f1da1ce65a6974ef6a (blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5); 548321c0d44bf166c895ad11d69bf25978425a54 (be98d82487246de323997d672db2f502a037ea08).
* R94 far_candidate (fixed-neighborhood theorem), 690f98573a880ecdf6849b63c49adbe3049f7804, for T(v)=-i sigma.v/2, the projector, Ward normalization and site stencil (R92 a78db3930d00255b0919f27177d4a6ac2633613a).

Let L=max(1,floor(beta^1/4)). Let Y_x be the sigma-algebra of all stored links outside a box of radius C L around x (include both endpoints in deciding separation; any sufficiently large fixed C). In every fixed 1<t<2,
    
    || E[beta(e_s(x)-E e_s(x)) | Y_x] ||_t <= C_t beta^-1/8.              (1)
    sup_h |Cov(beta e_s(0),beta e_s(h)) - C_Max,e(h~)| <= C beta^-1/8.   (2)

Here C_Max,e is the three-color R94 Wick kernel for the literal symmetric e_s, and h~ is a shortest lifted representative. (2) transfers to the original normalized signed AP readings. (1) concerns only the positive measure. We also obtain a mixed separated bound for the true finite-range q_(r,y)=partial_(m_y)F_r; see below. The coefficients/rates are estimates for rescaled cutoff-local observables, not continuum rates in a.

## 1. Rooted cube and strip words

Work in an embedded box of radius A L (fixed A large enough for the requested joint tests) rooted at a corner or center, using the coordinate-ordered tree g_z from root to z on lifted coordinates. Negative coordinates are allowed; paths have no repeated edge. Put U'_e=g_z U_e g_(z+e)^-1 and F_p=sqrt(beta) u(g_z U_p g_z^-1), with U=cI+T(u), I_p=1-c_p. Every fixed moment of |F_p| is bounded, by |u|²<=8 I_p; every fixed moment norm of the unitary chord of a plaquette is O(beta^-1/2), by ||U_p-I||_HS²=4 I_p. Supremums in the following estimates are *outside* expectation. Moving one unit step to its coordinate-ordered place in the path crosses <=3 straight runs, giving <=3 conjugated rectangular chords with lengths <=C_A L (cancellation of opposite collinear steps is exact). Bi-invariance, the R94 FUNDAMENTAL strip estimate and triangle yield

    || ||U'_e-I|| ||_2 <= C_A sqrt((1+L)/beta).                          (3)

Products of b rooted links (inverses allowed) hence have L² chord <= C_A b sqrt((1+L)/beta). This does not assert a single good event for all links.

For a deterministic strip made of j consecutive faces, replacing the path word y x^j by x^j y through j adjacent swaps gives the exact boundary word as the product of j conjugated face words, all with the same sign. Each swap compares paths with the same endpoints, its contribution a face conjugated by the common preceding path (length <=j+1); reversing an orientation is an inverse. This is in the rooted U' variables, so conjugating a common-root positive stored face uses such a short product of U' links (cyclic change of base costs at most four more). For a cube compare the two swap chains from xyz to zyx: swap positions 1,2,1 versus 2,1,2 (1 exchanges first two letters, 2 exchanges last two). Both path comparisons coincide, so one times the inverse of the other is identity. The six swaps run over the opposing faces in planes xy, xz, yz exactly once, opposite signs on parallel faces: signs equal those of the cubical boundary up to an overall sign. Prefixes and possible base changes cost O(1) rooted links, not O(L).

For unitaries W_i, expand a product minus I to first order with operator norm remainder <= sum_(i<k)||W_i-I|| ||W_k-I|| (telescope unitary prefixes twice). Apply the fixed bounded linear projection extracting u from the skew part: inverse has exactly negative u, and conjugation rotates u. For any fixed 1<=s<2, generalized Hölder gives, for a rail R of b links,

    || (Ad R-id)F_p ||_s <= C || ||R-I|| ||_2 ||F_p||_(2s/(2-s))
                          <= C_(A,s) b sqrt((1+L)/beta).

The quadratic product remainder for k conjugated faces, multiplied by sqrt(beta), is O_s(k²/sqrt(beta)) using their chord L^(2s) bounds (no independence). For a rectangle use ||sqrt(beta) u(U_rect)||_s <= C sqrt(1+j) by the actual fundamental strip. Thus, for strips wholly inside the chart with 1<=j<=C_A L, and each cube inside,

    || (d_2 F)_cube ||_s <= C_s sqrt((1+L)/beta),
    || sum_strip F_p ||_s <= C_s [sqrt(j)+ j² sqrt((1+L)/beta)].           (4)

All constants may depend on A. No lattice-strength expansion of each link in a long boundary word, no maximum over histories, and no approximation of the action by a Gaussian is used.

## 2. A compact Green decomposition, and directional partial summation

Use the ordinary oriented cubical complex of Z^4, faces stored at their positive base. With forward differences in d_1,d_2 and counting-measure adjoints, Delta = d_1 d_1^* + d_2^* d_2 = sum_i(2-S_i-S_i^*) componentwise. Define scalar Gamma by Fourier multiplier 1/D(k), D=sum_i|exp(ik_i)-1|². Integrable at zero in four dimensions; Delta Gamma=delta_0. For any fixed forward/backward difference D^m of total order m<=3,

    |D^m Gamma(z)| <= C_m (1+|z|)^(-2-m).

Indeed on a smooth dyadic momentum shell t the difference numerator vanishes to order m and its symbol divided by D has derivatives of order b bounded by C_b t^(m-2-b). Integration by parts M>2+m times in the largest coordinate yields C t^(2+m)(1+t|z|)^-M; sum both sides of t=1/(1+|z|). Remainder away from zero is smooth periodic. Choose a smooth cutoff chi, one in the unit Euclidean ball, zero outside radius 2. Put g(z)=chi(z/L)Gamma(z). For a unit face/color coefficient u (translate to its base), set

    h=d_1^*(g*u),  t=d_2(g*u),  w=delta_0-Delta g.
    u = d_1 h + d_2^* t + w*u.                                           (5)

All three terms have support within 2L+O(1); H=||h||_1 and ||t||_1 are <=C(1+L) by summing the first differences of g (shell count O((1+r)^3)). w is supported on the cutoff annulus L-O(1)<=|z|<=2L+O(1), with |w|<=C L^-4, |D_i w|<=C L^-5. To see the cancellation, use the discrete product rule for Delta(chi Gamma): besides chi Delta Gamma there are Gamma Delta chi and products of first differences of chi and Gamma with harmless shifts. On the annulus D^k chi=O(L^-k), D^k Gamma=O(L^(-2-k)); one extra difference proves the second bound. Thus ||D_i w||_1<=C/L (w need not be positive). Moreover for every unit face/color coefficient v,

    |(d_1 h)_v - P_(vu)| <= C L^-4,                                      (6)

since P u=d_1 d_1^*(Gamma*u) by its Fourier symbol and second differences of (1-chi)Gamma are uniformly O(L^-4). P_(vu) includes the exact staggered shifts and color delta. Integer shifts of the annulus, L initially bounded, and norms on finite face/color fibers only change constants.

For a fixed long axis of the face type of u, partition support of w into straight lines. On each use summation by parts from a common left endpoint just outside the cutoff cube to the common right endpoint: sum_i w_i F_i = sum_i (w_i-w_(i+1)) sum_(a<=j<=i) F_j. Face sums have length <=C L in the declared chart (lines not intersecting the support contribute nothing). Minkowski, (4), and the *total* l¹ bound of D_axis w give

    ||F(w*u)||_s <= C_s [L^-1/2 + L^(3/2)/sqrt(beta)].

Pairing (4) with t, also ||F(d_2^* t)||_s <=C_s L^(3/2)/sqrt(beta), by ordinary summation by parts on compactly supported lattice forms. No Green kernel on the finite torus, no ignored harmonic zero mode, and no probabilistic cancellation between lines are assumed.

## 3. Local Haar generator with a held, possibly unbounded exterior

Fix 2<p<infinity and s strictly between p'=p/(p-1) and 2 (s>1). Let B be an arbitrary L^p(mu_r) spectator measurable on links not moved by the chosen h; for the conditional conclusion use the entire exterior sigma-algebra. The result for bounded B follows e.g. by choosing a finite p. No derivatives of B and no independence hypotheses. The R94 vector field V_h left-multiplies the stored link e=(z,z+i) infinitesimally by T(Ad(g_z^-1)h_e); h is the deterministic test in (5). Let Phi=product_i F_(v_i), a fixed number k of real components of arbitrary chart faces. Three estimates in the actual law are

    || beta^-1/2 V_h F_v - (d_1 h)_v ||_s <= C_s H sqrt((1+L)/beta),
    || sqrt(beta) V_h E - F(d_1 h)/4 ||_s <= C_s H sqrt((1+L)/beta),
    || div_Haar V_h ||_infty + ||V_h F_r||_2 <= C H.                     (7)

Here the constants do not count all L^4 chart sites. Derivation: each derivative insertion into a four-edge plaquette has left coefficient a signed h_e rotated by a rooted prefix of <=4 links (including the inverse-edge correction). Its deviation from the corresponding signed h_e is bounded in L² by C |h_e| sqrt((1+L)/beta) using (3). In the skew projection of the derivative there is also multiplication by the unitary face rather than I; this costs O_s(|h_e|/sqrt(beta)) by the elementary chord. The derivative of the base path contributes a commutator bounded after scaling by C H |F_v-vector|/sqrt(beta), since the scalar part commutes and the open path uses each edge at most once. For the action, -Tr(T(v)U)/2 = v.u(U)/4 exactly. Sum the transported-coefficient discrepancies paired with the adjacent F_p via Holder using its bounded L^(2s/(2-s)); there are <=6 neighboring faces per edge. No derivative of a tree frame appears in a gauge trace. For divergence each coefficient's derivative in its own link sees at most one occurrence of this edge in its path; hence C H. R83 and triangle yield the drift part, independent of any goodness of the held exterior.

Integrate the Haar divergence of the density times Phi V_h holding all unmoved links fixed. This is valid with bounded measurable B by Fubini on moved links, even if coefficients depend on B's underlying links (the *function* B is constant in the inner integral). For general B truncate it, using convergence in L^p, the following uniform bounds, and fixed finite plaquette moments. In the product rule all k local factors are differentiated in turn; noncommuting color rotations have already been accounted for in (7). For an error term in L^s use 1/p+1/s<1 and control *all* remaining fixed-degree factors by Holder and R84; the same applies to the L² drift error. On replacing F(d_1 h) by F_u via (4)-(5), and d_1 h by P_(vu) on each differentiated coordinate via (6), obtain

    |E[F_u Phi B] - 4 sum_i P_(v_i u) E[(product_(j!=i) F_(v_j))B]|
         <= C_(A,p,k) ||B||_p delta(L,beta),
    delta=L^-1/2+L^(3/2)/sqrt(beta)+L^-4.                                (8)

Indeed the direct Ward defects after division by sqrt(beta) are bounded by C H(sqrt((1+L)/beta)+1/sqrt(beta))||B||_p. This proves (8) for every fixed p>2, also for B with no uniform supremum in the cutoff. No endpoint p=2 or TV control of an expanding-dimensional marginal is asserted. For the declared L, delta <=C beta^-1/8.

## 4. Conditional local energy, separated source and all-site Wick comparison

For one face p0, put v=u in (8) and sum the three colors. Since P_uu=1/2 (trace 3 among six orientations, symmetry; same color), and beta I=|F|²/8+beta I²/2 exactly with final term O_(L^k)(beta^-1) for every fixed k, it follows that

    |E[(beta I_p0-3/4)B]| <= C_p beta^-1/8 ||B||_p.

For spectator B on the complete exterior Y_x the same holds for each face in the finite e_s(x) stencil. Its weights sum to six, so E beta e_s=9/2+O(beta^-1/8); subtracting the true mean instead costs only another C_p delta ||B||_p. Duality on the exterior probability space proves (1). Importantly (1) is a bound on the conditional *mean* in L^t over exteriors, not essential-uniform pinning and not small conditional variance. For any fixed-degree local curvature moment the same recurrence can be iterated with B held if its read is disjoint from the union of the compact Ward supports.

For two faces at separation <=A_0 L, use a common coordinate-tree root and a chart enlarged by fixed multiples of L around *all* the observed faces to contain every Green test, partial sum and contributing cube. Iterate (8) with B=1 through at most four local components, keeping all observations in this same root frame. The result equals the actual oriented infinite-lattice Gaussian Wick moment up to C delta. The second-moment pairing for individual colors is 4P; therefore the same applies after energy reconstruction to the *true centered* covariance, with limit coefficient (3/2) P_(sigma tau)(h)^2 (two cross contractions times three colors times 4²/8²). For any larger separation take B=beta I_p' minus its mean, using (1)'s face version or (8). Choose A_0 above the support radius for that single-face calculation; the remote face read avoids it and its L^p norm is uniformly bounded. Thus the remote covariance is O(delta), while |P(h)|<=C(1+|h|)^-4 by the Gamma second differences. This proves (2) after the actual two finite stencils. Use shortest lifts in the torus for the near range; ambiguities at wrap or adding a bounded stencil shift only occur in the far range, where either Maxwell kernel is O(L^-8). In particular a true uniform upper bound C(1+|h|)^-8 holds for 1<=|h|<=c beta^(1/64). Beyond that range (2) gives an additive bound, not inverse-eighth-power decay. Since bounded gauge energies after rescaling have only polynomial supremum, R78 transfers their *unconditioned* one- and two-point functions and their centering to signed all-AP.

For the actual compressed local mass derivative q_(r,y), not a surrogate energy, fix p in (2,3) and note the R93 first-resolvent bound as restated in R94 actual_reflected_strip_moments (immediately following its displayed q_r L^(3/2) bound): ||q_(r,y)-s0(m)||_p <= C_p beta^-1/2 sqrt(log(2+beta)), hence the same for its true centered version up to factor two. Its complete stored-link read has radius R_q=O(r) with r of order beta² log beta (R78); use the actual complete radius if conventions enlarge the numerical constant. At distance >R_q+C L that mark is a permissible held B, and we obtain, per mass on mu_r,

    |Cov(beta e_s(x),q_(r,y))| <= C_p beta^-5/8 sqrt(log(2+beta)).        (9)

One optional improvement: for all epsilon>0 use R94 ||q-s0||_(3/2)<=C beta^-9/17 and interpolate with any fixed L^(3-eta) from the first-resolvent bound. Take 3-eta sufficiently close to 3 and p>2 sufficiently close to 2, both fixed depending on epsilon. At the formal limits eta=0,p=2 the weight of L^(3/2) is 1/2, so obtain ||q-E q||_p <= C_epsilon beta^(-35/68+epsilon) after absorbing logs. Thus (9) is also <= C_epsilon beta^(-87/136+epsilon), with neither endpoint exponent asserted. This extra mixed estimate is not a bound on Cov(q,q), on the signed conditional law, or on the fully normalized physical source.

## Scope and remaining problem

A uniform additive inverse power of beta at finite cutoff, even for all positions, is only inverse-logarithmic in N. In particular the substitution h of order 1/a in (2) does not pay any positive power of a. Equation (9) concerns a separated mixed response with one plaquette-energy leg; it does not identify the rough-field fermion source with that leg. Next unpaid step: separate the two distant score insertions in the errors in (8), rather than bounding the Ward residual in an unweighted L^s norm. No physical H3, tuned-mass result, D06 closure, or score/route change.
