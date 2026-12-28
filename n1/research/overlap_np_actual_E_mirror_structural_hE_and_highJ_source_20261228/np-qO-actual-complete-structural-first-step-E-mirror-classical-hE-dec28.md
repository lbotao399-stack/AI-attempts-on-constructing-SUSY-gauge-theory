# Complete structural first-Wilson-step E-mirror classical h_E in one symmetric cover-moment convention

Primary original gauge action and stationary recursion: November PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb at repository commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02; (8.15)-(8.19),(8.35)-(8.37),(9.2),(9.5)-(9.6),(9.18)-(9.22), Lemma16.1 exact Wilson startup. Literal original clover-source E mirror normalization from the previously signed raw gauge/contact and classical envelope reduction (the target \(\mathfrak h_E\)). This document completes the first-step structural classical scalar Hessian contraction in the explicitly defined common symmetric lifted-cover finite Fourier moment fixture at L=3,J=6,κ=1,n=4. It does not evaluate the selected multilevel delayed physical trajectory, and it does not assert a nonperturbative physical qO coefficient. In particular n4 is a structural moment mesh, not a claim that all geometric side conditions for an admitted nonlinear hierarchy hold at n4 or that a nonquantized affine field is periodic.

## 1. Symmetric exchange-wrap reconciliation

The independently accepted complete anchored exchange forcing and small-block inverse computed the actual source-anchored cubic forcing square, with exact per-alias Ward horizontal identity. The direct quartic and cubic cross pieces use the explicitly reviewed symmetric midpoint cover-moment convention. Their exchange counterpart requires the actual wrap correction from the prior independently accepted constant-gauge-response note, not simply inserting the anchored number.

The final directed checker implements that correction. Constant backgrounds obtained by translating the mirror affine field along coarse y1 or y2 are pure gauges generated respectively by ξ(y)=y0 or y3 (fine θ=x0/L or x3/L). Thus the actual constant-force stationary response uses p0 or p3 derivative of A0, not the affine translation direction p1 or p2. The full real derivative jet table includes all derivatives in p1,p2 through order three and mixed derivatives with one p0 or p3 and up to two p1,p2, with their actual lower subindices. Exact principal harmonic second derivatives are from the previously reviewed A0 identity and \(K_0=p²I-pp^T+O(p⁴)\); all third derivatives of the principal harmonic row vanish by full inversion parity, and nonprincipal derivatives of order <J vanish by (8.19). The code checks the actual \(Q_1A_0=I-\kappa^{-1}K_0\) interval identity in every required multi-index.

Use the exact separable ordered-frame symbol engine from the full opposite-color direct noise note, here only its previously verified first-background mixed predictor D1 and actual centered first-frame moments. Assemble the true affine force F and constant forces G_j from the actual Wilson term, rectangular predictor adjoints, and the centered coarse-frame row. The coarse-frame endpoint transpose in that row is \(1+e^{-ip_i}\), retained conjugated also under derivatives. The actual complete affine force Ward identity and both first derivatives are checked componentwise in every alias before quotient. The constant-gauge mixed response \(m_j=(2i J_e(\partial_{p_i}A_0)h,\ J_e E_w[\theta H])\), in the actual centered gauge, must satisfy \(q m_j=-G_j\). The checker independently assembles G_j with the true constant shift of every forcing component and verifies that equality interval-componentwise in both directions on the nontrivial n4 mesh. No replacement by a projected forced solution. These checks caught and corrected two earlier implementation mistakes (p-axis distinction and coarse endpoint conjugation); prior intermediate numeric correction values were not used.

The symmetric exchange correction is the true affine-wrap expression
\[
 \frac1{n^4}\sum_p\left[-i\partial_{p_j}\langle F,R G_j\rangle_p+
 \frac14\partial_{p_j}\partial_{p_k}\langle G_j,R G_k\rangle_p\right],\quad R=Q_0^{-1}.
\]
Actual \(R G_j=-m_j\) modulo vertical and horizontal F,G remove that vertical term. Compute the derivatives of the displayed pairings using explicit source/constant-force/mixed-response jets, never derivatives of a dense inverse. The remaining anchored exchange energy is independently re-evaluated from the same separable mixed predictor forcing using the actual positive 4-by-4 quotient solve and exact harmonic row, and agrees with the previous independent anchored force checker. Thus this calculation genuinely aligns the same-source midpoint exchange periodization to the symmetric second affine moment used by the direct quartics.

At n4 the final exact directed run (python check_np_actual_E_mirror_symmetric_exchange_wrap_reconciled_dec28.py 4 128, OPENBLAS_NUM_THREADS=1) yields:

- all actual stationary-column derivative invariant checks: PASS;
- complete constant adjoint row vs actual constant gauge response in both directions: PASS;
- complete affine Ward value and first derivatives: PASS;
- anchored exchange independent verification [−0.22430937200234846,−0.22430937125066092];
- symmetric wrap correction [−0.00456947564682689,−0.0045444248080832765];
- reconciled symmetric exchange [−0.22887884764917538,−0.22885379605874415].

The preceding anchored checker, with independently assembled explicit first-frame moments and 4-by-4 interval inverse, had yielded [−0.22430937187163566,−0.22430937138137277], which is contained in the new verification enclosure. The exchange correction remains an exact finite structural lifted-moment result, not a cutoff error estimate. This final four-axis program supersedes provisional wrong-axis and missing-conjugation runs, neither of which passes the nontrivial gauge-response check.

## 2. Complete same-structural-mesh scalar ledger

All summands use the literal normalized original E source \(O_E=t_s^{-2}(|L_1|²-|L_2|²)\), full mirror test b=t_s/4, full gauge/classical field-color conversion and physical counting. Centered stationary cubic and quartic affine moments use the explicit source-pair midpoint convention; the ordinary left logarithmic BCH is then applied at the actual unshifted source link labels, as required by the original stationary-action Taylor-coefficient then marked-source read. The two-source wrap correction aligns the exchange to that same midpoint convention. The source-lower and BCH-only pieces are computed directly from the true flat stationary Hessian on the finite Fourier mesh. This is a precisely declared common structural fixture; no claim that independent nonquantized finite-period affine configurations exist or that every other affine periodization convention agrees at n4.

The directed intervals at L3,J6,κ1,n4 are:

| Actual Hessian piece | Lower | Upper |
|---|---:|---:|
| \(K_2^O:K_0^S\), complete source lower all colors | 1.1528744135731543 | 1.1528744135746325 |
| \(K_1^O:K_1^S\), complete actual cubic centered symmetric + ordinary BCH coordinate part | 0.638156814511725 | 0.6381584583701696 |
| \(K_0^O:K_2^S\), BCH of stationary A2 | 0.08220979200300846 | 0.08220979200325464 |
| \(K_0^O:K_2^S\), BCH of stationary A3 | 0 | 0 |
| \(K_0^O:K_2^S\), direct Wilson centered quartic, all colors | −0.0031849816026977605 | −0.0031849815781221304 |
| \(K_0^O:K_2^S\), direct centered noise, parallel color | −0.0012605701280312895 | −0.0012605701238592865 |
| \(K_0^O:K_2^S\), direct centered noise, two opposite colors | −0.1049356311416826 | −0.10493562471687456 |
| \(K_0^O:K_2^S\), full symmetric reconciled stationary exchange | −0.22887884764917538 | −0.22885379605874415 |

The BCH(A3) term is identically zero by the independently accepted exact full-inversion argument in the original stationary logarithmic action, not a numerical near-zero assertion. The parallel-color exchange vanishes identically by the original Cartan stabilizer/inversion proof; actual two opposite colors counted once in the exchange factor −1/64. The complete parallel stationary quartic note also gave its Wilson component, but that component is not added twice: the table uses all-color direct Wilson once, and only its independently evaluated parallel noise term. The opposite noise calculation includes all actual ordered first/mixed centered frame jets and direct quaternion cubic normalization; the actual exchange includes the auxiliary coarse frame. No missing classical color or stationary quartic subcomponent remains at this structural first step.

Exact rational summation of the displayed directed decimal endpoints, with outward conversion, gives:
\[
 K_0^O:K_2^S\in[-0.2560502385185786,-0.25602518047434547],
 \qquad
 \boxed{\mathfrak h_E\in[1.5349809895663007,1.5350076914704567]} .
\]
The separate small checker uses exact Fraction arithmetic for the ledger and no nearest floating assumption in endpoint summation. The original classical cancellation criterion under all prior raw marked-model and mean-symmetry bindings would be \(\mathfrak h_E=3\kappa\). In this explicit structural fixture at κ=1 that equality is rigorously false. In particular the formal classical/raw mixed coefficient factor multiplying \(1/\beta\), if the quantum same-record/mean/paired bindings are granted for this fixture, is
\[
 (3-\mathfrak h_E)/2\in[0.7324961542647717,0.7325095052168497] .
\]
This last arithmetic is conditional on the already scoped raw-source model; the new result itself is classical.

## 3. What remains physically
This calculation is the complete classical Hessian coefficient for one explicitly defined original-kernel first-Wilson-start structural finite mode fixture, with all pieces in the same symmetric-cover-moment convention and actual source units. It is not a physical continuum coefficient, does not identify the actual selected L,J,κ or physical qO normalization, gives no cutoff error to a full-sized admitted period or any inherited state, and supplies no proof of nonzero beyond-all-orders correction. The actual higher inherited quadratic/cubic/quartic tensors may change the contraction; earlier geometric remainder forgetting and recent-level joint stationary algorithm do not force the same number. The actual full source-free quantum model, paired reference normalization and mean-vector symmetry remain separately required for the physical reverse source. No score or gate completion.


## Independent final audit
944_ward_math independently replayed the exact symmetric exchange checker n4 batch128, exit0, all response derivative invariants, both actual constant-gauge identities and complete affine Ward value+first derivatives PASS. Directed anchored verification, wrap correction and reconciled exchange exactly equal the recorded endpoints. Actual rectangular phase adjoints (conjugated Eph and Epi), four-axis derivative product/quotient with harmonic second derivative and odd zero, true centered m_C and 2i∂A0, q m=−G substitution and symmetric moment signs accepted. This is the stipulated structural midpoint-cover n4 fixture only.

Final ledger independently ACCEPT same n4 structural roster: source lower, cubic+BCH cross, A2 BCH, A3 BCH inversion zero, all-color direct Wilson exactly once, only parallel noise separately, two opposite direct noise, reconciled exchange including both opposite colors once (parallel exchange zero). Fraction rerun exact intervals; additionally replacing printed decimal bounds by exact represented binary64 endpoint fractions leaves the final outward intervals unchanged. h_E [1.5349809895663007,1.5350076914704567], conditional raw factor [0.7324961542647717,0.7325095052168497]. Same midpoint-cover convention and source units; no admitted arbitrary periodic nonquantized affine field, selected trajectory or continuum coefficient. Independent mathematical review, not external refereeing.
