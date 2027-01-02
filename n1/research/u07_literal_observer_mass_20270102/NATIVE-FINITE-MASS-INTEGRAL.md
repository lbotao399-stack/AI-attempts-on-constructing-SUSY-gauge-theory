# Actual finite mass source polynomial under the literal native gauge integral

This is a finite-cutoff source bridge for the actual U01 definitions used in the strict NativeBinding. It provides the genuine finite physical integrability premise for the draft ActualMassPolynomial.lean theorem (draft remains pending strict replay). It does not furnish the all-depth normalized marked source or a bound uniform in depth/volume, and no positivity of a local massless Pfaffian is assumed.

## 1. Exact physical matrix and bounded support

Let n be the actual finite side, N=12n⁴, and U the original physical SU(2) link configuration in ActualFiniteSU2OverlapU01.lean (the exact strict donor source in NATIVE-BINDING-REPLAY). The native massive matrix is m·1+(1-m)D, with D the original half-overlap polarity series. Its native charge C is the site/color diagonal lift of -J_spin gradingSpin; hence C is unitary in counting norm. The actual orderedMajorana matrix is, exactly,
\[
 A(U;m)=A_0(U)+m A_1(U),\qquad
 A_0=C D,\quad A_1=C(1-D),
\]
with the same physical ordering slotOrder on both matrices. This is the actual finite affine derivative, not the auxiliary occupied inverse or a simulated Gaussian law. The full raw signed mass operator in centered occupation variables comes from -X^T C m X/2 and its exact spin pairs, as in ACTUAL-SIGNED-MASS-UNIT; the draft native ActualMassRow.lean binds its noncommutative pair contraction and all-AP mode. The polynomial argument below works directly on the original physical Berezin fieldWord and does not require a centered inverse.

The strict GaugeAdmission donor proves on the actual nonzero native gaugeDensity each fundamental oriented plaquette chord norm is <1/120 (operator norm, L2Operator scope). NATIVE-LOCAL-KINETIC proves for the actual Wilson H on this very support H² in [1/2,49] and the stated native polarity series equals H(H²)^-1/2 by its convergent finite spectral sum. Thus D=(1+Vpol)/2 with unitary Vpol, so both ||D||≤1 and ||1-D||≤1. Since C is unitary, every entry in A_0 or A_1 in the actual ordered orthonormal physical counting basis has modulus at most one. This uses a Wilson polarity gap, never a physical D inverse or Hamiltonian gap.

## 2. Exact coefficient bound in the original raw word

Use the literal original finite orderedWord(N,k,A,f) definition in the strict donor. For k>N or N-k odd, the coefficient is zero by its original rule. For valid k put r=(N-k)/2. Keep the original permutation of all N ordered slots, the external rows in order j=0,...,k-1, and the actual pair positions k+2j,k+2j+1. The normalization is exactly 1/(2^r r!). For every fixed permutation pi the mass-dependent product is
\[
 \prod_{j=0}^{r-1}(a_{\pi j}+m b_{\pi j}),
\quad a_{\pi j}=A_0(\pi(k+2j),\pi(k+2j+1)),\quad
 b_{\pi j}=A_1(\pi(k+2j),\pi(k+2j+1)).
\]
Its degree d coefficient is exactly the sum over subsets S of the actual r pair positions with |S|=d of the product of b entries in S and a entries at all remaining positions. It is zero for d>r. This is just expansion of that finite commutative **matrix coefficient** product; it does not commute the external odd letters or change their original permutation sign. The draft native ActualMassPolynomial.lean directly reuses this expansion, the original ordering, the sign of each permutation, the original fixed external row product, the constant prefactor and the original leftSourceCoefficient sign (-1)^{k(k-1)/2}. Evaluation in m is the actual original native fieldWord and vacuum, including configurations of zero vacuum.

For any fixed external row functions f_j(U,i), Borel and bounded by M_j on the physical gauge support, let c_d(U) be the actual fieldWord coefficient. The preceding unit matrix-entry estimate and the exact number of permutations imply on that support
\[
 |c_d(U)|\le
 \frac{N!}{2^r r!}\binom rd\prod_{j=0}^{k-1} M_j,\qquad 0\le d\le r.
\]
No massless inverse or local Pf division. The bound applies also to the original leftSourceCoefficient because its additional sign has modulus 1. This is intentionally an enormous finite-volume bound, not an RG bound.

For an actual raw physical equation row the literal native definition has spacing factor a sqrt(a) and D_m with the full true matrix, so on [0,1] as a row operator D_m is a contraction. Its affine constant and first mass coefficient are both bounded by a sqrt(a) times the counting row norm of the actual input, by the preceding D and 1-D contraction. In particular if the input spin/color row has entries bounded by M, its norm is at most sqrt(N) M. Physical current curvature/clover coefficients, literal finite adjoint/fundamental path transports and spin matrices are bounded on this compact finite gauge carrier. For fixed actual original local current/incident rows with these factors and their fixed finite profile sums, the external coefficients are bounded on the finite support, with any finite lattice spacing factors retained. If an actual equation row itself carries m then expand its own affine two terms before inserting it in the original ordered external slot. This increases the degree bound by at most one per such row and replaces the external row bound by the sum of its own fixed coefficient bounds; it does not turn an equation incidence into an independent fermionic line. This is solely a bound for the fixed original raw finite source, not for an unconstructed generated occupied history.

## 3. Genuine finite Haar coefficient integrability

The literal native gaugeDensity is the product over exactly 6 n⁴ oriented coordinate planes of exp((beta/2)traceReal U_p) and the genuine collar integral, with the other factors equal to one. For any matrix in the bump definition, on its nonzero branch the denominator 1-240²(2-ReTr) is positive, hence exp(-inverse) is in [0,1]; on the other branch it is zero. The actual Haar collar is an integral of the product of two such bumps against the canonical probability Haar, so it lies in [0,1]. The native fundamental trace theorem on the actual SU(2) plaquette gives traceReal≤2. At beta≥0 the literal actual gaugeDensity is therefore between zero and exp(6 n⁴ beta), with respect to the actual linkMeasure, the finite product probability Haar. No density redefinition.

All the coefficients needed here are measurable on this support. The actual fundamental, adjoint and plaquette functions are continuous finite matrix functions; the cutoff bump is Borel, its shifted integral against fixed probability Haar is Borel (bounded product-measurable function), hence the physical support {gaugeDensity≠0} is measurable. On that set each partial polynomial sum in the literal polarity series is continuous and its norm converges uniformly by the actual common H² interval and the absolutely summable binomial majorant. Thus the restriction of D to this support is Borel (in fact its spectral expression agrees there). Weighted fieldWord coefficients outside the support are zero, regardless of the value of the native polarity tsum there; they can be represented by the measurable zero extension of their bounded support values. The actual bounded Borel raw observations and finite coordinate sums/products preserve measurability. This proves measurability of the full weighted coefficient, without pretending the outside-support physical sign function needs a global continuous extension.

The original Haar measure is probability, so multiplying the explicit bound of §2 by exp(6 n⁴ beta) proves integrability of every actual fixed coefficient. Therefore the original physical numerator at mass m is exactly
\[
 \operatorname{numerator}(\beta,m,k,f)
 =\sum_{d=0}^{r} m^d\int dU\,\operatorname{gaugeDensity}(\beta,U)c_d(U).
\]
There is only one integral and its true physical matrix and row data. The vacuum polynomial is the same expression with k=0 and empty external word; the physical expectation divides by this very integrated denominator only where it is nonzero. It does not divide by the value of the Pfaffian at any separate U, and the same formula applies to its zero-mass singular configurations. The exact finite left-source sign and the affine physical equation factors extend by the same algebra. This establishes the finite analytic input of mass expansions on the literal gauge source and its coefficientwise integration; it does not supply a lower bound of the normalized physical vacuum, selected geometry, all-depth generated marked integrability or the required quantitative observer convergence.

The draft Lean artifact for this finite algebra uses the integrated coefficient identity after genuine coefficient integrability supplied here at the mathematical level. Its strict native replay is pending the sequential ActualMassRow dependency; do not report it kernel-checked before that replay.
