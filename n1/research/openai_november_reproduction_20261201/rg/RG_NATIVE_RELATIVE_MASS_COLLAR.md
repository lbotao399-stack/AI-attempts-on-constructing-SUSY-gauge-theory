# Relative localization of native mass tilts on primitive collars

Follow the exact strict-strip positive angular donor and the rectangle of RG_NATIVE_SEPARATED_MASS_CONTACT.md. Work on the same original fine gauge field and primitive tag/noise seeds, with the same frozen site profiles, flags, charge structure, collapsed lift, AP seam and Wilson law. The finite range \(\rho=O(1+L)\) and Schur bounds of the angular precision are the donor's, and its real part is at least \(H_U\succeq hI\), \(h\asymp\beta^{-1}\). This result gives local likelihood *evaluations*, not a replacement law for sampling collars.

## Buffered compression estimate

For \(E=\operatorname{supp}v\), let \(B=\{x:\operatorname{dist}(x,E)\le r\}\), \(r>\rho\). At parameter \(s\), use the literal principal precision \(A_B(s)=P_B A(s)P_B|_B\) and define
\[
 X_B=\exp\left(\tfrac12\int_0^a\operatorname{ReTr}[A_B(s)^{-1}B_v]\,ds\right),
 \qquad X=p(A(a))/p(A(0)).
\]
Here the block formula defines a positive real determinant-ratio evaluation; it does not assert a new conditional sign or a standalone Pfaffian orientation on \(B\). Each angular bonus/terminal block needed to determine the entries of \(A_B\) is calculated from the original primitives in a padded collar about \(B\), of width \(C(\sqrt{\beta}+L+1)\) by their support and frozen-seed dependency. Crossing lift contributions to diagonal entries are retained if present in the principal submatrix. This is not a redefinition of the flags, history or AP clock.

Let \(S\subset B\) be the inside rows with nonzero cross-cut block \(C=P_B A P_{B^c}\), so \(\operatorname{dist}(E,S)\ge r-\rho\), \(\|C\|\le C_0\). For \(R=A^{-1}\) and \(R_B=A_B^{-1}\), the exact block equation gives
\[
 P_E(R-R_B)P_E=-P_E R_B P_S\, C\, P_{B^c} R P_E ,
\]
where the compressed inverse is extended by zero. Every principal compression and both conjugated orientations preserve \(h/2\) accretivity under the donor's clipped distance weights: compression commutes with all the diagonal weights, and contracts the same Schur perturbation bound. Consequently the first leg has norm at most \(2h^{-1}e^{-\alpha(r-\rho)}\), the second at most \(2h^{-1}e^{-\alpha r}\), \(\alpha=c/\max(\beta,L)\). Since the spin/color multiplicity per site is fixed, tracing against \(B_v\) and integrating gives the pointwise deterministic relative error
\[
 |\log X-\log X_B|\le \epsilon_X=C a h^{-2}\|v\|_1e^{-\alpha(2r-\rho)}.
\]
All bounds hold uniformly in allowed curved fields and primitive realizations, not just a typical flat chart. The diagonal block at \(E\) has two distance factors; using only one inverse block across the boundary loses one. The corresponding \(\epsilon_Y\) holds on the other collar around \(F=\operatorname{supp}w\). A radius \(r=\rho+O(\max(\beta,L)\log(2+\beta^2(a\|v\|_1+b\|w\|_1)/\eta))\) makes their sum at most \(\eta>0\), by choosing a sufficiently large numerical constant. For a single site and \(L=O(\beta)\), the solve is on \(O((\beta\log(2+\beta^2a/\eta))^4)\) fine sites, rather than \(N^4\). For \(L\le N^{1-\gamma}\) and bounded polynomial source norm the padding is \(o(N)\). This does not establish savings if \(L\) is terminal and comparable to \(N\).

## The original joint marginal, and a sufficient quantitative dependence target

Use \(X_B,Y_D\) on the joint primitive collar marginal of the *same* positive native \(\mu_{00}\). Then
\[
 \left|\log\frac{\mathbf E(XY)}{\mathbf E X\,\mathbf E Y}
       -\log\frac{\mathbf E(X_BY_D)}{\mathbf E X_B\,\mathbf E Y_D}\right|
 \le 2(\epsilon_X+\epsilon_Y).
\]
This needs no lower bound on the possibly tiny covariance or on individual ratios. Including the separated contact and original signed restoration from the preceding result adds \(C ab\mathcal L_\beta e^{-2\alpha d}\|v\|_2\|w\|_2+C e^{-c'\beta^2}\). Thus successful confidence on the localized positive normalized cross ratio gives the original signed pressure rectangle with explicit deterministic bias on the log scale. The variance of the estimator is a separate issue; this bound does not localize arbitrary odd or Ward marks.

For disjoint padded primitive collars, the only remaining connected term is correlation of their actual native joint law. If that joint law's likelihood ratio with respect to its product marginals is between \(e^{-\kappa}\) and \(e^\kappa\), the localized log cross ratio is bounded by \(\kappa\), uniformly for all these nonnegative tilts, including extensive ones. A weaker maximal-correlation bound \(\rho_*\) gives at most \(\rho_*\sqrt{\chi_X^2\chi_Y^2}\) for the absolute normalized covariance, where \(\chi_X^2=\mathbf E(X_B/\mathbf E X_B-1)^2\). When this is below 1 the absolute log cross ratio is bounded by \(-\log(1-\rho_*\sqrt{\chi_X^2\chi_Y^2})\). Plain total variation of joint vs product on its own does not control unrestricted reweightings: for Bernoulli marginals of rare probability \(p\), the perfectly correlated draw has TV \(2p(1-p)\) but joint rare event / product rare event ratio \(1/p\); positive near-indicator weights inherit that disparity. Consequently eliminating explicit fermion crossings or refining the solver does not certify independent collar sampling, a sign, or the pole gate.

## Exact replay

The accompanying JavaScript checker runs 46,357 checks: integer nonsymmetric tridiagonal fixtures verify the precise double-restriction inverse identity over edge and hopping signs, determinant-ratio differences and a separate decay bound on their first diagonal; a joint-law rational example checks the exact signed covariance factor without imposing independence. The checks are finite algebra replays, not native gauge-ensemble measurements.

## Optional sharper prefactor from the same heat diagonal

The donor in fact gives the stronger real-form bound \(H_U/2\) for the conjugated precisions, not only \(h/2\). For a principal compression it becomes \(P_B H_U P_B/2\), and the inverse of this latter positive block satisfies \((P_B H_U P_B|_B)^{-1}\preceq P_B H_U^{-1}P_B|_B\) (positive Schur complement). The native heat-diagonal estimate gives \(\operatorname{Tr}(P_x H_U^{-1}P_x)\le C\) uniformly. Therefore a conjugated inverse leg with one fixed site endpoint and arbitrary distant other endpoint has Hilbert–Schmidt norm at most \(C h^{-1/2}\), from \(H^{-1/2} S H^{-1/2}\), \(\|S\|\le2\); use the compressed version for the inside leg. The trace of the product on each site is then at most \(C h^{-1} e^{-\alpha(2r-\rho)}\). Summing \(|v_x|\) replaces \(\beta^2\) by \(\beta\) throughout the collar error/radius estimates without changing their range or scope. The earlier \(h^{-2}\) statement is valid even without this additional heat-diagonal input.
