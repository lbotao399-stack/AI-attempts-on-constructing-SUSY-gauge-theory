# Exponentially accurate native reflection Gram on two deep mirrored finite patches

Work on the canonical isotropic even \(N^4\) AP identity exterior and choose a finite set of positive-half variable links \(S_+\), together with its mirror \(S_-\). They are at distance at least \(\ell\) from either temporal interface, and distance \(d\) from one another. Require disjoint plaquette neighborhoods. Use the original conditional Wilson, collar and Haar weights with identical (reflected) positive-half restrictions. The proof applies to the unrestricted admitted patch rectangle when the near-identity retained neighborhood exists, or to a regular restricted rectangle with separately certified original vacuum lower bound. Let \(F_i\) be fixed finite-degree physical half-local marks with bounded row and coefficient norms, including literal in-half gauge-dependent transports and contacts; the marks do not span the cut.

Write \(A_0=CD_0\), \(A_{12}=CD_{12}\) and \(\Delta A_\pm=C(D_\pm-D_0)\) for the two isolated histories. Define \(V_\pm=\Pi_\pm\Delta A_\pm\Pi_\pm\), with \(\Pi_\pm\) the strict-half site projections. Literal physical link reflection sends the corresponding skew quadratic \(\frac12\psi^TV_+\psi\) to the negative-half quadratic on the reflected history, since the free reference is reflection invariant, both endpoints are projected, and the isolated native skew action obeys the same reflection covariance. This requires the original AP seam/rephasing and oriented positive exponent, not a switch of charge convention.

Let \(A_*=A_0+V_++V_-\) be only a deterministic comparator. Bilateral localization of the Wilson sign resolvent at both admitted endpoints gives
\[
 \|A_0^{-1}(A_{12}-A_*)\|_1\le C_M(e^{-c\ell}+e^{-cd}).
\]
For isolated truncation, terms outside the patch half have at least one position at distance \(\ell\); sum the exponentially localized kernel over both positions and use the uniform free AP \(\ell^1\to\ell^2\) column estimate. For the joint minus additive comparison, the exact resolvent inclusion–exclusion contains both separated defects, costing \(e^{-cd}\); the same relative nuclear estimate was proved for the regular-patch comparison and its derivation uses Wilson endpoint gaps, not Fine \(D_i\) gaps. All relative perturbations with respect to \(A_0\) have bounded nuclear norm uniformly in \(N\).

Divide bare gauge constants common to the fiber and let \(d\rho_+\) be its positive-half Haar–Wilson–collar factor. These gauge weights factor exactly because no plaquette touches both patches. For the comparator numerator divided by the positive free Pfaffian \(p_0\) define the half polynomial
\[
 H_i(\psi_+)=\int F_i(U_+,\psi_+)\exp(\tfrac12\psi_+^TV_+(U_+)\psi_+)\,d\rho_+(U_+).
\]
Evenness of the skew quadratic preserves its ordering with any odd mark. The comparator Gram is exactly \(\langle\Theta H_i\,H_j\rangle_{0}\) in the free vacuum. The comparison uses free *Majorana* positivity, not an extrapolation from interacting RP: [Kikukawa–Usui, arXiv:1005.3751, Eq. (2), (3), (5)–(11) and Sec. IV](https://arxiv.org/pdf/1005.3751) prove it on the equal even periods with AP time, half-overlap at negative Wilson mass 1, positive exponential, order-reversing link reflection \(t\mapsto1-t\) and \(C\gamma_0\) on the Majorana column. In the native real temporal gamma frame \(C\gamma_4=-\gamma_4 C\), which is the literal reflection matrix from our B02 cubic sign audit; the \(1/2\) Majorana quadratic coefficient differs at most by positive field rescaling. Three identical color copies follow by direct sum of the free cross-action representation. Use the original free-normalized orientation; global Berezin orientation cancels from normalized expectations. Thus the displayed comparator Gram is nonnegative (in the literal reflection convention).

The actual undivided marked numerator differs in each entry by at most
\[
 p_0 C_{F,M}\,\rho_+(\mathbf1)^2(e^{-c\ell}+e^{-cd}).
\]
Use the oriented Pfaffian polynomial with separate auxiliary skew rank-two source variables, one for each pair in the actual fixed exterior monomial. On the fixed source polydisc their relative trace norms are uniformly bounded by the free column estimate. Insert a separate auxiliary variable multiplying \(A_{12}-A_*\); its Cauchy circle can have radius \(c/(e^{-c\ell}+e^{-cd})\) by the relative nuclear estimate, so the difference at 1 costs the stated small parameter. This remains valid at any individual singular Pfaffians; no covariance inverse of those histories is introduced. Gauge marks are integrated with the same product \(d\rho\), and contact coefficients are retained termwise.

Let \(Z_{12}>0\) be the true conditional positive Pfaffian body. Then on a fixed finite test space the *actual* normalized Hermitian Gram satisfies
\[
 G_{\rm phys}\succeq \frac{p_0}{Z_{12}} G_{*,0}
   - C_{F,M}\frac{p_0\rho_+(\mathbf1)^2}{Z_{12}}
      (e^{-c\ell}+e^{-cd}) I .
\]
Here \(G_{*,0}\) includes the unnormalized half-polynomials \(H_i\) above. The previous actual near-identity Haar lower bound gives \(p_0\rho_+(\mathbf1)^2/Z_{12}\le C_M(2+\beta)^{C_M}\) for the admitted rectangle, with positive collar and a fixed number of variable links; regular restricted tests can instead use their verified local Pf margin. Thus eigenvalue negativity is at most exponentially small with this true normalization. Any certified comparator Gram eigenvalue above its stated error gives strict native positivity for that test space. The \(O(d^{-9})\) color-singlet odd estimate supplies no lower margin on its own: for a possible null comparator direction, this lemma permits exponentially small negative eigenvalues and does not prove exact RP. Interface-touching patches, a growing number of links, additional AP cut geometries without convention checking, and the full ambient gauge integral remain open. No score claim.
