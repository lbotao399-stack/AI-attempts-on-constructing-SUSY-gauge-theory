# Actual literal mixed auxiliary contacts and Ward receiver

Scope: source-level mathematical proof and exact finite exterior-algebra replay, not native target replay or a physical Ward limit. On the pinned source 986dd35e0c0c930b90b0cd5886fb066ff7126be0 use Paper/Bilinear (shear_kernel, shear_det, pair_average, second_integral, fiber_bilinear, six), Paper/Grassmann (form), Paper/Vary (slopeForm), Paper/Variation (pairSlope, pairForm, linkForce, link_identity), Paper/Supervariation (variation, response, variation_identity) and Paper/Invariance (site_quarter and fiber_rotation). The same literal cutoff, component order, auxiliary phase and regular/index-divisible-by-four hypotheses are retained. No mass gap is used.

## 1. Full ordered shear

Write C0 = onSpin chargeConj, D = overlap, and H = C0 D, in the original component basis. The actual shear in fiber_bilinear changes sigma_i into xi_i + lambda_i; the first independent Gaussian has matrix -C0, the second H. The scalar first integral is nonzero, orientation fixed. Its ordered covariance is kappa_ij = C0(j,i) = -C0(i,j), NOT C0(i,j). In particular .six gives the centered raw bilinear with constant -6. The independent first integral and the literal shear, without dividing by any raw Pfaffian, give for every polynomial S
```
fiber_U(S) = c_aux * berezin(gaussian(H) W_kappa(S)).
```
The all-degree Wick map W sends the ordered word i1,...,ir to the sum over all partial matchings of the positions. Each pair (a,b), a<b, contributes kappa_{i_a i_b}, and the remaining lambda letters keep their original order. The sign is the permutation taking the ordered pair blocks to the front and leaving the unmatched positions in their original order. Pair-block exchanges are even. To prove the Gaussian formula, use the right Berezin Gaussian parts identity repeatedly on the first remaining xi slot, choosing its partner j with sign (-1)^(j-2); the empty Gaussian integral provides the same c_aux. The independent lambda slots anticommute with the xi slots, giving exactly the same partial-matching sign on expanding each sigma. This yields the recursion
```
W(i1,...,ir) = lambda_i1 W(i2,...,ir)
  + sum_{j=2}^r (-1)^(j-2) kappa_{i1 ij} W(i2,...,hat(ij),...,ir).
```
Adjacent interchange and repeated-index cancellation hold because the original sigma generators are exterior generators (and the same recursion establishes alternation for any skew kappa). No injectivity of the word enumeration is needed.

For independent skew eta, W_kappa W_eta = W_(kappa+eta): each final matching can be colored by the stage at which each pair was removed, and the composed matching sign is the full sign because moving whole pair blocks past one another is even. Summing the two colors of each pair proves the identity. Thus W_-kappa is the exact inverse. Both commute with right exterior derivative: the removed derivative position is unmatched; its right deletion sign is unchanged when complete pair blocks cross it. Gauge derivatives commute because kappa is constant.

For physical ordered marks O_j=W(S_j), their inverse product is S_1 star ... star S_m. It is the same partial matching expansion with only cross-block pairs and per-pair covariance -kappa. For an internal pair, the choice of removal by the inner W or outer W_- cancels, including its sign; every fixed final matching admits these independent choices. This proves the formula for repeated or overlapping slots too. The product is associative by conjugation. It is not ordinary auxiliary multiplication.

## 2. Actual three-color contacts

B_chi^sigma = sum_{a,s,t}(C P_chi)_{st} sigma_s^a sigma_t^a at one site, where C=chargeConj. Then W(B_chi^sigma)=B_chi^raw=plainBilinear(lambda)-6. Write F.lambda_u for any gauge-dependent strength linear combination with the same anchored site and actual color.

At coincident site:
```
W^-1(B_chi^raw (F.lambda_u))
  = B_chi^sigma (F.sigma_u) - 2 F.(P_chi sigma)_u;
W^-1((F.lambda_s)(G.lambda_t))
  = (F.sigma_s)(G.sigma_t) + C_st sum_a F^a G^a;
W^-1((B_chi^raw)^2)
  = (B_chi^sigma)^2 - 4 B_chi^sigma - 12;
W^-1(B_+^raw B_-^raw) = B_+^sigma B_-^sigma.
```
For the first identity the pairs (1,3),(2,3) have opposite matching signs; antisymmetry of CP makes their sum -2 CP kappa sigma = -2 P_chi sigma, since kappa=-C, C^2=-1. The second uses -kappa=C with the literal ordered slots. For the square each color block b=+2 sigma_0 sigma_1 or -2 sigma_2 sigma_3 has W(b)=b(lambda)-2. Its square in lambda is -4 b(lambda)+4, hence inverse -4 b(sigma)-4. Distinct colors have no mutual contractions, giving the 12 total constant. The opposite chirality contact vanishes because C is chirality diagonal. A mixed-chirality axial bilinear likewise has no internal kappa pair. At separated sites cross contacts are zero; distinct marks with overlapping support require the full expression, not separate subtractions.

The quarter charges are +/-1 per sigma slot, modulo four. Each kappa-pair removes two equal chiralities and hence charge 2 modulo four. The actual fiber invariance on the admitted regular, index-divisible-by-four set selects only total charge 0. For a physical raw ordered pair lambda_p lambda_q and separated external H, the inverse image is (sigma_p sigma_q-kappa_pq) W^-1(H). For same chirality, the quadratic pair contributes only with the charge-2 component of W^-1(H), and its scalar only with charge 0. Cross-color epsilon pairs have no scalar contact, so vanish exactly in the separated charge-0 sector; they need not vanish for charge 2 or overlaps. This is why the one-point raw B=+6 result cannot be applied indiscriminately to mixed Ward rows.

## 3. Exact induced physical variation and response

Use the actual right derivative d_i and linkSlope D_{mu,a} at fineSite(x); no left-derivative substitution. The last-slot cross pair has sign (-1)^(r-j), so
```
W^-1(W(S) lambda_t) = S sigma_t - sum_i kappa_it d_i S.
```
Consequently the literal finite variation acting on S is conjugated to
```
delta_tilde_alpha S =
 sum_{mu,a,t} gamma_mu[alpha,t] (
   (D_{mu,a} S) sigma_(x,t,a)
    - sum_i kappa_{i,(x,t,a)} d_i D_{mu,a} S)
 + sum_{s,a} gluinoShift[alpha,s,a] d_(x,s,a) S .
```
The shift is precisely the original -beta/2 sum F gamma_rho gamma_sigma C. The second derivative is an actual simultaneous gauge/Grassmann contact. It cannot be thrown away by treating delta_tilde as a derivation of ordinary auxiliary multiplication. The original graded right rule is preserved on the induced product.

For each turned link on an actual strict regular differentiable germ, set M=pairSlope=C0 D', where D' is the true overlapSlope. The original skewness of pairForm and its derivative give M^T=-M, D'^T C0=C0 D'. The quadratic form is 1/2 sum_{pq} M_pq lambda_p lambda_q. The sum M_pq kappa_pq = tr(M C0) = -tr(D'), and the true right derivative of form(M) is sum_p M_pi sigma_p. Therefore
```
W^-1(form_lambda(M) lambda_r)
 = form_sigma(M) sigma_r + (tr D')/2 sigma_r
   - sum_p D'_{rp} sigma_p .
```
Indeed the cross contact is -sum_p (M kappa)_pr sigma_p = sum_p(C0 D' C0)_pr sigma_p = -sum_p D'_{rp} sigma_p. This fixes both signs and the half-trace with the literal C0. No inverse D or nonzero Pfaffian is needed.

Write r=(x,t,a), M_mu,a=C0 D'_mu,a and H=C0 D. The original response is conjugated to
```
R_tilde_alpha =
 - sum_{mu,a,t} gamma_mu[alpha,t] (
   (logSlope_mu,a + (tr D'_mu,a)/2) sigma_r
   + form_sigma(M_mu,a) sigma_r
   - sum_p D'_mu,a[r,p] sigma_p )
 - sum_{s,a} gluinoShift[alpha,s,a] slopeForm_sigma(H)_(x,s,a).
```
The original logSlope is used, including the original undivided identity on cutoff support; no new division. slopeForm retains exactly the source 1/2(M_qp-M_pq) convention. The formula is pointwise where the actual strict regular slope skewness holds. The full literal variation identity, after the constant shear, is
```
integral w fiber(delta_tilde S) = integral w fiber(S star R_tilde).
```
Here the general statement always uses R_tilde=W^-1(response), with the displayed pointwise expression as its strict-germ specialization. This is the original finite smooth-test Ward identity, not a new Ward assumption.

## 4. Quarter-charge receiver and distance boundary

For an external S of definite charge q, the first gauge insertion and the gluinoShift derivative change charge by -chi_alpha: gamma_mu flips chirality and the two-gamma C shift preserves it. The extra simultaneous derivative changes charge by +chi_alpha, since the contracted derivative removes an index of the same chirality as the turn letter. Decompose R_tilde into its odd pieces R_- and R_+ of charge -chi_alpha and +chi_alpha. If q=chi_alpha, the lhs selects the ordinary insertion/shift piece; the rhs selects an even number of cross pairs from R_- and an odd number from R_+. If q=-chi_alpha, the lhs selects the simultaneous derivative piece, and rhs selects opposite cross-pair parity. Even external q gives zero on both sides. These are exact ordered source channels, not a claim that all physical Ward contacts cancel. An actual external normalization matrix must act on these physical slots before one can combine its projected rows.

Even with an external marker supported away from x, response is not strictly onsite: the overlap slope M_mu,a has remote endpoints, and the ordinary overlap in the shift slopeForm has a remote leg. The anchored actual pairSlope weighted total-entry bound and native overlap row locality (ACTUAL_ANCHORED_FIERZ and the Step02 receiver) imply that any cross contraction from a remote external site at distance >=R to a response endpoint is bounded in coefficient norm by C(1+beta) exp(-cR) times fixed-degree external coefficient sums. Each kappa pair is onsite and hence forces at least one remote response endpoint. The trace correction and logSlope times sigma_x have no remote cross pair. For the shift the explicit beta factor is retained; the actual weak bound can replace it by beta*t where justified. This estimate is in the original component coefficients only. To deduce a normalized distant suppression, one still needs the original physical scalar receiver, the actual external Z and rates which beat beta and the marked coefficients. Gauge-only concentration is not a bound on an arbitrary mixed fermionic polynomial. In particular no fixed-stage estimate here is extrapolated down the hierarchy.

The remaining physical requirement is the normalized, renormalized *full* response-minus-current-divergence receiver on the actual test subspace, including these ordered contacts, the actual cutoff/branch terms, the charge-compatible physical normalization and the original hfin/hup/hb annulus controls. The exact conjugation diagnoses the required mixed source; it does not supply BreakingVanishesOnM or a target T-row.

The independent integer replay verifies all short words including repeated letters, arbitrary skew composition, derivative/multiplication, cross-block matching, the actual three-color contact coefficients and the full literal skew C D' quadratic/turn trace/row formula. It is a finite algebra check supporting the general proof, not a native Lean result.
