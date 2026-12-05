# Exact local semigroup reference certificate with no global Wilson gap

Uses the original #325 Majorana body and either \(M=D\) at the physical massless point or \(M=A=D+\alpha P\) for the literal positive retained-width pivot. Full AP, Wilson action, original spectator contacts and untwisted gauge integral are unchanged. This strengthens the fixed-exterior conditional repair theorem: a finite reference-local joint semigroup norm replaces a global Wilson gap at *both* endpoints. What is not proved is a strong asymptotic probability for this certificate under the original marked normalization.

## Reference-local norm and true conditional repair

Let \(H_0=\gamma W(U_0)\) at a fixed-exterior reference, \(H=\gamma W(U)\) at a candidate differing on \(k\) links. Let \(E_e\) select the finitely many endpoint spin/color coordinates of link \(e\), so
\[
 \Delta H=H-H_0=\sum_{e=1}^k E_e^\dagger L_e E_e.
\]
The matrices \(L_e\) have bounded norm, and on a cap of link radius \(\delta\) around \(U_0\) they are \(O(\delta)\). Both overlap signs are evaluated on their original defining domains. Assume the reference is invertible and oriented \(p_0=\mathrm{Pf}(CM_0)>0\), but no quantitative Wilson gap. Put
\[
 \mathcal L_e=\sum_{\pm}\int_0^\infty
 \|M_0^{-1}\gamma e^{-s|H_0|}\Pi_\pm(H_0)E_e^\dagger\|_1\,ds ,
\]
where the injection has a fixed-width set of columns. This is a genuinely source-local test of the reference, not \(\|M_0^{-1}\|\) nor \(\|H_0^{-1}\|\). It is finite at any nonsingular finite reference, but its scale matters.

For reference eigenvalue \(\mu>0\) and candidate eigenvalue \(\lambda<0\),
\((\mu+|\lambda|)\langle\phi_\mu,\psi_\lambda\rangle=-\langle\phi_\mu,\Delta H\psi_\lambda\rangle\); for opposite colors of signs the corresponding transposed sign gives the other cross term. Consequently the *entire* difference of positive projectors is exactly
\[
 \Pi_+(H)-\Pi_+(H_0)
 =\sum_{\pm}\int_0^\infty
 e^{-s|H_0|}\Pi_\pm(H_0)\Delta H\Pi_\mp(H)e^{-s|H|}\,ds.
\]
This follows by the reference/candidate cross basis; same-sign matrix elements vanish. The candidate right factor has operator norm at most one, regardless of its small modes. With \(D-D_0=\gamma(\Pi_+(H)-\Pi_+(H_0))\), this proves
\[
 \|M_0^{-1}(D-D_0)\|_1
 \le \sum_e \|L_e\|\,\mathcal L_e .
\]
There is no candidate or reference gap condition in this trace estimate. For the physical massless law, it gives the full determinant comparison. For the retained pivot, add the exact measured term \(\alpha\|M_0^{-1}(P-P_0)\|_1\); this is separately fixed-block rank and must be bounded in the reference test, not automatically discarded. In a common rooted-gauge comparison where the two P projections are actually equal, it is absent. On real small cap variations one can instead use the exact finite-span projection change and a reference localized column bound on that span.

If \(\sum_e \mathcal L_e\le kL\), then every candidate body obeys \(p(U)\le p_0 e^{CkL}\); under a small real cap \(\delta\le c/(kL)\) one has \(\|M_0^{-1}(M-M_0)\|_1\le 1/2\) (include the projection term if relevant), so invertibility and sign persist throughout the cap and \(p(U)\ge p_0 e^{-CkL\delta}\). This uses \(\log\det(I+K)\) with \(\|K\|\le1/2\), not analytic continuation through a presumed global reference gap. In particular any actual Wilson crossing in that cap can be ignored on the usual defining domain; the exact overlap body comparison is from the semigroup identity. Integrating this cap in the literal \(3k\) Haar variables, taking \(\delta=c/(\beta+kL+b)\), yields the earlier fixed-exterior conditional Gibbs tail with per-link cost \(CL+C\log(\beta+kL+b)\). A fixed-rank actual spectator majorant \(+\rho J\) contributes \(\rho^{-r}\exp(\rho\|M_0^{-1}J\|_1/2)\), preserving each explicit test vector norm and contact. No signed Ward denominator is replaced by the vacuum.

A useful measurable sufficient moment, if available, is the physical mean of \(\mathcal L_e^q\) for some \(q>0\) under the required actual law or conditional slab. One can also estimate its semigroup integral by applying Cauchy–Schwarz with \((1+s)^{-a}\), \(a>1/2\), to the measured quantity \(\|M_0^{-1}\gamma e^{-s|H_0|}\Pi E^\dagger\|_2\), converting the problem to local positive joint resolvent moments. Cold finite-range filtering makes the Wilson low projection on \(E^\dagger\) exponentially small, but by itself supplies no rate in the *size* of the low eigenvalues. Extremely small resonances remain an actual issue; do not divide by the cold penetration estimate to assert a uniform local norm.

## Actual positive fraction criterion and an explicit normalized nonzero subset

For the original physical vacuum, the GW eigenpair product has nonnegative coefficients in \(m^2\), with the orientation fixed. On a nonsingular massless field \(p'(0)=0\), \(p''(0)=\tfrac12 p(0)\mathrm{Tr}(S_0^\dagger S_0)\), \(S_0=D^{-1}-I\). Singular-field second derivatives are nonnegative. Therefore for every real \(m>0\) near zero,
\[
 \mathbb E_{p_0}\|D^{-1}\|_{\rm HS}^2/V
 \le 12+\frac{4(Z(m)/Z(0)-1)}{m^2 V}.
\]
On any stationary subevent with a specified Wilson gap \(g\), trace per volume of the endpoint-resolvent column squared norms is bounded by this exact positive physical mass susceptibility times the fixed contour norm (integrate over contours first). Markov and the genuine cold-buffer coverage can then produce a quantitative positive fraction of references if both the susceptibility and missing phase-space probabilities are controlled. This is an explicit sufficient test, not a proof of either assumption; finite-volume chiral mixtures may have substantial physical susceptibility.

Independently there is a proven open, nonzero normalized subset of actual physical histories with tame local certificate, not just a planted single fixed configuration. In a gauge around the trivial flat AP reference assume the total lattice \(\ell^4\) norm \(\|a\|_4=(\sum_e\|U_e-I\|^4)^{1/4}\) is smaller than a fixed \(c\). This permits finitely many local perturbations at amplitudes independent of N, not just a coordinate-wise \(N^{-1}\) cube. The discrete four-dimensional AP Sobolev norm \(\|u\|_4\le C\|\nabla u\|_2\) follows by zero-mean antiperiodic extension to the doubled torus and standard lattice Sobolev (or the piecewise multilinear extension and continuum critical Sobolev on the doubled torus). Free Fourier ellipticity then gives \(D_f^{-1}\gamma(z-H_f)^{-1}:\ell^{4/3}\to\ell^2\) uniformly on the fixed sign contour by duality. Meanwhile \(\|H-H_f\|_{\ell^2\to\ell^{4/3}}\le C\|a\|_4\) by local multiplication and Hölder. Small \(\ell^4\) also implies small operator-norm Wilson perturbation. The contour resolvent identity yields \(\|D_f^{-1}(D-D_f)\|\le C\|a\|_4<1/2\), ensuring positive body and transporting actual local AP inverse columns. Applying the contour argument to \(e^{-s|H|}\Pi_\pm(H)\), analytic on separated positive/negative Wilson contours, gives a bound \(C e^{-c s}\) on the reference column norm in \(\mathcal L_e\), uniformly N. The free reference column estimate is the same AP \(\sum |p|^{-2}/V<\infty\) bound; the perturbation is controlled by the above Hölder-Sobolev argument before multiplying by \((I+D_f^{-1}(D-D_f))^{-1}\).

For any chosen box one may require the \(\ell^4\) condition only on its untouched exterior in an allowed common gauge, then set the varied links to the flat reference there to obtain the previously needed exactly exterior-compatible positive reference. The true original physical normalized measure of such exterior data is strictly positive and can be lower bounded by its encompassing spanning-tree coordinate cap of radius \(c/N\): tree Haar factor \(N^{-3(3V+1)}\), stationary Wilson cap cost at most \(CV\), and actual \(p(D)\ge e^{-CV}\) by Weyl at the free AP gap. Compared with the true axial upper for the partition, this is at least \(\exp[-C V(1+\log(N/\sqrt{\beta}))]\) in the intended regime. It is only an exponentially small certified subset, not typicality at the prescribed logarithmic coupling. Bounded actual finite marked terms may be added by the exact rank cofactor majorant but no signed source lower is inferred.

## Exact physical counterexample to cold geometry alone

All plaquettes may be exactly identity while the physical massless AP local reference norm is arbitrarily large. Take spatial trivial holonomies and temporal SU(2) toron \(\mathrm{diag}(e^{i\theta},e^{-i\theta})\). In the two charged adjoint colors the time phase is \(e^{\pm2i\theta}\). At \(\theta=\pi/2\) that phase cancels literal AP, introducing charged zero-momentum modes of D; the finite-range Wilson sign kernel still has its uniform free gap, and the configuration has index zero. For nonzero \(\eta=\theta-\pi/2\) tending to zero, \(p(D)>0\), but a physical coordinate source in a charged color has local inverse column norm at least \(c/(N|\eta|)\): the lowest allowed charged momentum has size \(2|\eta|/N\) and its normalized site overlap is \(N^{-2}\). The eight charged low spin/color modes give a Pf zero of order four along this one-parameter flat toron curve. Actual Pf weighting can suppress such resonances, but neither local cold geometry, global flatness, a Wilson sign gap, nor index zero yields a configurationwise local reference bound. These facts and the source-local semigroup criterion identify the missing physical distribution estimate without pretending that the tiny certified cap settles the ambient problem.


For the retained pivot term, one can stay in the original common gauge rather than re-gauge each history and inadvertently change the list of \(k\) affected links. Each altered rooted projection is supported on the touched b-blocks, with rank \(O(1)\) per touched block and operator variation \(O(b\delta)\) for a cap of original link radius \(\delta\). Thus adding \(\|M_0^{-1}\mathbf1_B\|\) to the certificate, for those actual touched block coordinate spaces, controls the projection variation with cost \(O(\delta)\|M_0^{-1}\mathbf1_B\|\) per block after multiplying by \(\alpha\asymp b^{-1}\); arbitrary candidates cost \(O(\alpha)\|M_0^{-1}\mathbf1_B\|\). This is an additional explicit local test, not an assumption of equality of positive-width projections.

## Deterministic sparse low-Wilson rank from local admissibility defects

The actual Wilson low eigenspace may be dense or extremely close to zero, but its dimension is bounded by the number of sufficiently hot plaquettes, without a global smoothness assumption. In the earlier \(H^2=W^\dagger W=I+\sum_{\mu<\nu}\{C_\mu,C_\nu\}+E\) expression, fix a real finite-degree polynomial \(B_\mu=p(C_\mu)\) uniformly approximating \(\sqrt{C_\mu}\) on \([0,2]\) so the operator-norm error in \(B_\mu^2-C_\mu\) is a sufficiently small constant. Then
\[
 \{C_\mu,C_\nu\}=2 B_\mu C_\nu B_\mu+
 [B_\mu,[B_\mu,C_\nu]]+O(\epsilon)
\]
with a uniform operator error, and the first term is nonnegative. The double commutator is a fixed finite sum of bounded finite-range shifts times elementary commutators of distinct covariant hops; this is obtained by expanding powers and telescoping products. Each elementary \([T_\mu^{\pm1},T_\nu^{\pm1}]\) is a unitary shifted local multiplication by the plaquette defect. Likewise \(E\) is a fixed degree expression in these elementary commutators. In their quadratic forms move the finite shifts to the two vector factors and use \(2|u_x||u_y|\le |u_x|^2+|u_y|^2\), obtaining a negative bound by \(C\sum_x\sum_{p:\operatorname{dist}(x,p)\le r}\|I-U_p\|\,|u_x|^2\) for fixed \(r,C\). This pointwise form avoids replacing sparse hot defects by their global maximum. For \(u\) vanishing on the \(r\)-neighborhood of faces with defect above a sufficiently small fixed threshold, the remaining potential is a uniformly small constant. Hence \(H^2\ge g_*^2\) on that finite-codimension subspace by min-max, and
\[
 \dim\mathbf1_{[-a,a]}(H)\le C\,\#\{\text{hot plaquettes}\}
 \quad (a<g_*).
\]
Both original physical and positive pivot pressure bounds imply \(\mathbb E\dim \Pi_{\rm low}/V\le C/\beta\) at original logarithmic coupling. Within a cold R-buffer one also has exponential suppression of the low projector applied to each tested endpoint, by polynomial filtering. These are two valid controls of the normalized number of Wilson near-zero modes and of their local penetration; neither controls their magnitudes in the semigroup integral or supplies the distinct massless physical Dirac localized column bound. No ambient conclusion is based on low-mode counts alone.
