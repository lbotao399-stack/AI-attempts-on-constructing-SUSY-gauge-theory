# Exact Pfaffian orientation and two-cluster factorization around a repaired heavy background

The [squared-defect split](WILSON_BAD_SITE_SQUARED_SCHUR_AND_DIRICHLET_EDGE.md) keeps bulk inverse control but loses the Pfaffian sign. For **repairable, separated defects**, one can recover the orientation and magnitude entirely in a finite **first-order Hermitian** matrix without taking a Dirichlet compression of the bulk.

Let \(H=\gamma_5D\) for the original real-adjoint AP Wilson operator. In the [spin antiunitary convention](WILSON_DEFECT_PAIRED_COFACTOR_ENVELOPE.md), \(J^2=-1\) commutes with both \(D\) and \(\gamma_5\), so \(H\) is Hermitian with Kramers pairs. Along any real smooth parameter path through fields where \(H\) is nonsingular off isolated crossings, the relative real Majorana Pfaffian sign is the parity change of the number of negative Kramers pairs of \(H\). Indeed \(\operatorname{Pf}(\mathcal C D)^2=\det(\mathcal C\gamma_5)\det H\); locally its analytic sign change is the sum of the odd crossing orders of the eigenvalue pairs, which is exactly the parity of the inertia change. Equivalently a smooth Pfaffian orientation on this affine family is a fixed sign times the signed product of one eigenvalue per Kramers pair. For a nongeneric isolated zero on a real-analytic path, use the analytic eigenvalue branches of the Hermitian family. Each branch multiplicity is even off coincident crossings, so half of the determinant zero order has the parity of the change in negative pairs; this avoids choosing an orientation at the zero itself. This does not read a signed square root from \(D^\dagger D\).

Suppose a repaired field (same original extent and AP seam) has Hermitian \(H_0\) with a genuine full-volume gap, for instance via the heavy plaquette criterion on that field. The repair assumption is nontrivial: it is **not** implied by the approximate number of bad plaquettes, and one does not know that arbitrary defects can be so repaired. Write \(H=H_0+U B U^\dagger\) where \(U\) is an isometry onto the nonzero range of the perturbation and \(B\) is invertible there. That space is \(J\)-invariant, so all small Hermitian blocks retain paired spectra. Define \(W=-B^{-1}-U^\dagger H_0^{-1}U\). Schur elimination of the two invertible choices in the Hermitian block matrix
\[
 \begin{pmatrix}H_0&U\\U^\dagger&-B^{-1}\end{pmatrix}
\]
gives exact
\[
 n_-^{\rm pair}(H)-n_-^{\rm pair}(H_0)
   =n_-^{\rm pair}(W)-n_-^{\rm pair}(-B^{-1}),
 \qquad
 \left|\frac{\operatorname{Pf}(\mathcal C D)}{\operatorname{Pf}(\mathcal C D_0)}\right|
   =\left|\frac{\det W}{\det(-B^{-1})}\right|^{1/2}.
\]
This tracks zeros too (the large matrix is singular iff \(W\) is), with signs stated for nonsingular configurations. A localized large perturbation is allowed; no inverse or Pfaffian orientation of a cut bulk is used.

For two separated repairs supported on disjoint site sets, take \(B=B_1\oplus B_2\). Then \(W\) has diagonal \(W_1,W_2\) corresponding to the isolated defects and cross block \(E=-U_1^\dagger H_0^{-1} U_2\). If \(\sigma_{\min}(W_i)\ge\delta_i>0\) and \(\kappa=\|E\|/\sqrt{\delta_1\delta_2}<1\), the exact Schur complement \(W_2-E^\dagger W_1^{-1}E\) has the same inertia as \(W_2\) (the perturbation norm is \(<\delta_2\)). Therefore the relative Pfaffian signs of the two isolated defects multiply, and, writing \(p_{12},p_i,p_0\) for their actual real Pfaffians,
\[
 \left|\log\left|\frac{p_{12}p_0}{p_1p_2}\right|\right|
 =\frac12\left|\log\left|\det(I-W_2^{-1}E^\dagger W_1^{-1}E)\right|\right|
 \le\frac{\dim_{\mathbb C}W_2}{2}\frac{\kappa^2}{1-\kappa^2}.
\]
If \(H_0^2\) has finite range two with spectrum in \([a_0,b_0]\), then \(H_0^{-1}=(H_0^2)^{-1}H_0\) gives the same Neumann off-support bound as the separated cofactor note, \(\|E\|\le\|H_0\|a_0^{-1}q^{\lceil(d-1)_+/2\rceil}\) for separation \(d\) and \(q=(b_0-a_0)/(b_0+a_0)\). Thus signed vacuum factorization is quadratic in the small cross-core link, with an exact orientation, rather than a pointwise assumption that the Pfaffian is positive.

This concerns separated repairable defects with local **signed** Schur gaps and a verified gapped full reference; it leaves small \(\delta_i\), topological orientation of the chosen reference, overlapping clusters, and relative size of the propagated current in the full gauge measure untouched. The conditional sign reduction is intended for a marked dilute-defect comparison, not as a proof of the ensemble Ward endpoint.
