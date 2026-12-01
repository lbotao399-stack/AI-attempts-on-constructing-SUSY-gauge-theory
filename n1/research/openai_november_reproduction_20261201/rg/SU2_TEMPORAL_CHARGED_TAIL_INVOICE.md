# Actual temporal rectangle transfer and its charged denominator

This note uses the original zero-\(\theta\) Wilson–Majorana physical trace, not a positive replacement for the signed Haar functional. Pins: canonical \(F=e^R\det b\,\Gamma(b^{-1})e^{R^\dagger}\) and the mass comparison, 47d2c5de6e57f84328261c47aefac4ae17a6a7fb, stage35_followup_20261124/sources/signed_mass_transfer_boundary.md; original physical coherent-source transfer  f368a97fba6afa57ba472e898fe71144a4a1aa5d, cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md. The first actual averaged/coordinate fast-pivot decomposition supplies exponential lengths, not a physical charged partition bound.

## 1. Exact charged thermal insertion on an empty interval

Consider a normalized Wilson rectangle in a **fixed** irreducible SU(2) representation \(J\), with two spatial paths \(\gamma_1,\gamma_2\) between the same distinct spatial sites \(x,y\) and temporal sides of \(r\) steps. The two spatial words need not be identical. Suppose its interval and endpoints avoid the slots of the actual original bounded canonical clover/fermion source marks. Temporal gauge can be chosen on this interval, since it does not wrap the trace seam. Temporal Wilson sides then propagate the original colors through \(r\) transfers.

Let \(d_J=2J+1\) and \(\rho=V_J(x)\otimes V_J^*(y)\), with equivalent dual convention on the carrier. In the original gauge and Fock Hilbert space tensored with the carrier, \(X_\rho\) is the same canonical positive operator restricted to diagonal Gauss invariants. Write \(X_0\) for the physical charge-free restriction, and \(Z_\sigma=\operatorname{Tr}_{\mathcal H_\sigma} X_\sigma^N\). Gauge covariance of the open spatial line gives a well-defined operator \(B_\gamma:\mathcal H_0\to\mathcal H_\rho\) on states, multiplying by the vectorized matrix \(D^J(U(\gamma))/\sqrt{d_J}\) with the appropriate dual index. Each matrix is unitary, so \(B_\gamma^*B_\gamma=I\), pointwise and after Haar transport. In the standard \(T=A^{1/2}KA^{1/2}\) convention it commutes past the canonical **multipliers** on the two spaces (not past kinetic \(K\)); use the original unitary polar changes on these spaces if expressing the insertion in the kinetic-centered \(X\) basis. These changes preserve the isometry norm.

Expanding the color contraction at the two spatial paths and each temporal transporter in the coherent trace gives the exact insertion \(B_{\gamma_2}^* X_\rho^r B_{\gamma_1}\) in place of \(X_0^r\). The factor \(1/d_J\) in the Wilson loop is the product of the two \(1/\sqrt{d_J}\)'s. This is the fixed charge carrier of the temporal legs, not an assumption that the Wilson rectangle commutes with the charge projector. The trace exterior to the interval still carries the original Gauss projection, both physical source arcs, and the AP coherent trace. All original bounded source multipliers \(U_a\) remain outside this interval and their half-transfer factors are included in the untouched time powers.

Schatten Hölder across the two Hilbert spaces (or in their direct sum) places exponent \(N/r\) on \(X_\rho^r\), exponent \(N/a_i\) on each remaining \(X_0^{a_i}\), and \(\infty\) on the isometries and the bounded \(U_a\). Since \(r+\sum a_i=N\),
\[
 \frac{|\operatorname{Tr}_{0}(\cdots B_{\gamma_2}^* X_\rho^r
               B_{\gamma_1}\cdots)|}{Z_0}
  \le \left(\prod_a\|U_a\|\right)
           \left(\frac{Z_\rho}{Z_0}\right)^{r/N}.
 \tag{1}
\]
For a bounded source normalization this is volume-free except for the actual charged/free partition ratio. The statement also applies to a finite linear combination by keeping each absolute coefficient. It does not state an absolute bound for an arbitrary grouped analytic atom after expanding that atom in characters; the absolute color-decomposition coefficients must be controlled separately.

## 2. A controlled negative tube using original canonical mass comparison

At \(m=0\), the unprojected fixed-holonomy canonical trace has nonnegative real integrand in its Haar integral, even when the holonomy is independent at every spatial vertex. Indeed these holonomies enter as the actual coherent seam twist; the remaining Majorana Pfaffian is nonnegative by continuation from positive bare mass, where the accretive spin-scalar Wilson part prevents zeros for all compact links. Therefore the exact Gauss character projection gives
\[
 Z_\rho(0)\le d_\rho\, Z_0(0),\qquad d_\rho=d_J^2 .
\]
This convention uses the invariant space tensoring the carrier. If one instead counts the whole isotypic multiplicity with its representation-space copy, there is an extra \(d_\rho\); the normalized observable in (1) uses the former convention.

At \(m\in[-1/2592,0]\) let \(\alpha_m=1+m\). The original canonical mass comparison on each occupation sector gives \(\alpha_m^{6N^3}X_\sigma(0)\preceq X_\sigma(m)\preceq X_\sigma(0)\) in the kinetic-centered convention, equally for \(\sigma=\rho,0\) since the same positive Fock comparison commutes with both projections and does not act on the carrier. By eigenvalue monotonicity and trace powers,
\[
 \frac{Z_\rho(m)}{Z_0(m)}\le
             d_\rho\,\alpha_m^{-6N^4}.
\]
Insert this into (1). Its true loss is \(d_\rho^{r/N}\exp(6rN^3|\log(1+m)|)\), not the entire charged partition cost outside the marked interval. For any family of normalized temporal rectangle functions with absolute coefficient tail bounded by \(C\exp(-aR)\) at elementary word length \(R\), \(r\le R\), and \(d_\rho\) fixed, its complete dressed tail on bounded source channels is summable at the actual physical **vacuum normalization** if \(|m|\le a/(24N^3)\) and \(N\) is large. In that tube \(6N^3|\log(1+m)|\le a/2\), so the remaining decay is at least \(e^{-aR/2}\) with polynomial geometric counts included in the tail coefficient bound (or charged by reducing \(a\)). This applies in particular on the much thinner nonpositive \([-1/(12N^4),0]\) window when it is the prescribed domain; it does not apply to a pole-scale mass of size \(-1/\log N\). It also requires each temporal interval to avoid the original source slots; crossing a mark requires its literal charged contact dictionary.

At \(R=C_p\log N\) one can absorb any fixed-degree polynomial number of positions for the stated channels and get \(O(N^{-p})\) relative to \(Z_0(m)\). For normalized current Wronskian control, one must still divide by the actual \(W/Z_0^2\) and keep the independent other history. The bound does not give that current margin.

## 3. Precise scope at pole scale

Uniform fast-pivot accretivity supplies exponential spatial/temporal localization but does not control \(Z_\rho/Z_0\) of the unblocked signed theory. The new exact charged invoice would be summable at pole-scale mass if actual charge growth satisfied, for the representations capping the fully decomposed atom and its empty temporal interval,
\[
  \frac1N\log\!\left(\frac{Z_\rho(m)}{Z_0(m)}\right)
      \ \le a-\epsilon
\]
with \(a\) the paid rooted atom exponent and \(\epsilon>0\); additive losses from number of carriers and source norms must be charged separately. A switch to a bare Fourier vacuum or an absolute-Pfaffian auxiliary cannot supply this same denominator. Literal local Casimir estimates in physical_local_casimir_moments.md are polynomial for **fixed** number of active links and representation degree. Applying their worst-case cost at length \(R\) with \(s\) or \(k\) growing as \(R\) yields \(N^{O(sk+s)}\), which cannot be absorbed by \(e^{-aR}\) at \(R\asymp\log N\). Gauge-action matching subtracts the exact contacted parallel elementary plaquette if the Ward insertion uses that mark; it does not remove intermediate carriers of arbitrary temporal loops. Full pole-scale charged bounds, source-crossing contacts, and the physical-current margin remain separate. No grading criterion is assumed closed.

A sharper source-relative invoice is available on a complete folded marked term without replacing its physical state by the thermal vacuum. Write the neutral complement as two actual half-amplitudes \(A,B\), keeping all original sources and arcs. The charged insertion is the Hilbert–Schmidt inner product of \(X_\rho^{r/2}B_{\gamma_2}A\) and \(X_\rho^{r/2}B_{\gamma_1}B\). Thus its modulus is at most
\[
 \|X_\rho^{r/2}B_{\gamma_2}A\|_2\,\|X_\rho^{r/2}B_{\gamma_1}B\|_2 .
\]
To pay it directly at the original current scale, the required ratios are those norms divided by \(\|X_0^{r/2}A\|_2\) and \(\|X_0^{r/2}B\|_2\), respectively, wherever nonzero. A subexponential bound in \(r\) on these actual charged **current-sandwiched** norms is sufficient and would be stronger than the vacuum ratio (1). Merely proving a charged vacuum bound cannot infer a current-sandwiched one; the original \(\|X_0^{r/2}A\|_2\) may be much smaller than its global thermal Hölder bound. Complete current orientations then must still be combined before taking the signed two-history Wronskian.
