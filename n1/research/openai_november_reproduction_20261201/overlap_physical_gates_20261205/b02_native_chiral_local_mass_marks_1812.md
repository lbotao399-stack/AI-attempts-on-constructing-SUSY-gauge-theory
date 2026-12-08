# B02 exact native chiral local insertion process, odd index exchange, and genuine four-row bulk cancellation

Original adjoint overlap and exact mass normalization \(D_\mu=\mu+(1-\mu)D_0\), both native AP cuts, fixed original Wilson/Haar/strict collar at β=4 log N. Every seam expectation below is with the actual Pf-conditioned row for its own corner and actual positive μ. This provides an exact sign component, genuine site localization and odd cancellation, not a sign proof for the full paired current.

## Exact chiral mass mark and odd index cancellation

Let \(A=D_0^\dagger D_0\). Normality and \(\gamma_5\)-Hermiticity give \([A,\gamma_5]=0\); the adjoint Kramers \(J=C^{-1}{\sf conj}\) commutes with \(A\) and \(\gamma_5\) (\(\gamma_5^T C=C\gamma_5\)). In each conjugate nonreal eigenvalue quartet of \(D_0\), the eigenspaces of \(\lambda,\bar\lambda\) are exchanged by \(\gamma_5\); the two chirality components of the \(s^2=|\lambda|^2\) eigenspace thus have equal dimension two (one quaternion coordinate each). Let \(z_\pm\) count exact zero Kramers pairs in each chirality. Write \(\operatorname{qdet} C=\sqrt{\det_{\mathbb C} C}\) with positive branch for positive self-dual matrices, extending by polynomial. The actual Pf is
\[
 p_\mu(U)=\mu^{z_- -z_+}\operatorname{qdet}_{+}\!\bigl(A_++\mu^2(1-A_+)\bigr),\qquad
 B_+(\mu)=\frac{\mu^2(1-A_+)}{A_++\mu^2(1-A_+)}.
\]
This identity includes every real zero pair without presuming even index. At s=1 the product is 1. Taking the log mass derivative gives the actual conditional count \(z_- -z_++\operatorname{Tr}_{\mathbb C} B_+\) (no factor error: each qdet factor has derivative \(2 B\) per quaternion eigenvalue). This agrees with the exact polynomial mixed Bernoulli count, including deterministic zero occupancy.

Under the actual lattice time reflection, spin \(S=i\gamma_1\gamma_2\gamma_3\) commutes with spatial gammas and flips \(\gamma_4\), hence flips \(\gamma_5\). Combined with the AP-preserving unitary site pullback (and its sign seam rephasing) it gives the Wilson and polar-overlap reflection covariance. Thus \(z_- -z_+\) is exactly reflection-odd. In genuine integrated seam rows, reflection fixes 00 and 11 and exchanges 01↔10, preserving their actual native gauge/Pf densities at the same μ. It follows that the \((+,+,-,-)\) signed mean of this topological index count is **zero exactly**, even when nontrivial sectors have positive μ Pf weight. Hence the true \(\mu\ell'(\mu)\) is the signed four-row sum of the local chiral occupancies \(2\times\frac12\operatorname{Tr}(P_x B_+)\). This topological odd exchange does not make the nonreal-pair occupancy an odd observable or give its sign.

## A genuine site-local quaternion principal-minor count

At each fixed U, choose a J-paired local basis of \(\mathcal H_+\) (spin-color dimension 6 complex per site), and real scalar fugacity \(Z=\sum_x z_x P_x\) commuting with J. The generating function
\[
 {\cal G}_U(Z)=\operatorname{qdet}_{+}(I-B_+ + B_+^{1/2} Z B_+^{1/2})
\]
is that of an actual positive site mark field. Proof for B<1: put \(L=B(I-B)^{-1}\ge0\); factor \(I-B\) and expand \(\operatorname{qdet}(I+Z^{1/2}L Z^{1/2})\) into quaternion principal minors. This expansion follows directly from Pfaffian \(\operatorname{Pf}(C\,\cdot)/\operatorname{Pf} C\) in a J-paired basis: entries from the identity select each whole paired coordinate or none, and the remaining principal Pfaffian is the corresponding positive semidefinite Moore minor. Each coefficient is thus nonnegative. Extend to B=1 on exact zero modes by continuous polynomial limit. At Z=I total weight is 1. At scalar z the total site count \(X_+=\sum X_x\) is exactly independent Bernoulli count over the chiral quaternion spectral values of B; its zero-mode contribution is deterministic. Actual global polynomial count is \(z_- -z_++2X_+\), so taking a site-local realization has not changed the native mark distribution. One can independently choose ± chirality with fair coin if a reflection-covariant mark law is desired; both corrected counts agree in law given U.

For disjoint regions E,F within coordinates of the positive-chiral space, differentiation at Z=I of \(\frac12\log\det(I+(Z-I)B_+)\) gives
\[
 E[X_E|U]=\tfrac12\Tr P_E B_+,\qquad
 \mathrm{Cov}(X_E,X_F|U)=-\tfrac12\Tr(P_E B_+ P_F B_+)=-\tfrac12\|P_E B_+P_F\|_{\rm HS}^2 .
\]
This is an exact nonpositive fixed-history component. In each physical Pf-conditioned seam row it survives as
\[
 \mathrm{Cov}(X_E,X_F)=-\tfrac12E_U\|P_E B_+ P_F\|_{\rm HS}^2
      +\mathrm{Cov}_U(\tfrac12\Tr P_EB_+,\tfrac12\Tr P_FB_+).
\]
Do not silently discard the original gauge-covariance term. This is a local fugacity result; it is not a sign claim for the nonlocal four-geometry mass contrast.

## Actual bulk cancellation under arbitrary four seam laws

For \(\mu\le\mu_0<1\),
\[
 B_+(\mu)=\frac{\mu^2}{1-\mu^2}\bigl[(\mu^2+(1-\mu^2)A_+)^{-1}-I\bigr].
\]
If two admissible full histories have identical links in a host half but arbitrary different links in the other half and seams, their exact \(\Delta A\) is localized in a two-leg exponential weight W of distance to all changed stencil links. Indeed uniform gapped Wilson sign difference factors \(\Delta D_0=W K W\) with bounded operator K even for arbitrary seam data, and multiplying by D, D† preserves the weighted bound via exponential locality. The inverse of \(\mu^2+(1-\mu^2)A\) has weighted norm \(C\mu^{-2}\) at rate \(c\mu\), via imaginary resolvents of the Hermitian Dirac dilation of \(D_0\) at \(\pm i\mu/\sqrt{1-\mu^2}\); it remains true after chiral compression. Hence exact resolvent difference yields, for site's bounded-rank projection,
\[
 \left|\tfrac12\operatorname{Tr}P_x\bigl(B_+(U)-B_+(U')\bigr)\right|
 \le C\min(1,\mu^{-2}e^{-c\mu\,{\rm dist}(x,\mathrm{changed})}).
\]
Use two inverse legs, the outer factor μ², and Fourier-free positive-mass locality; the cap by a constant follows from \(0\le B_+\le I\). All histories can differ in seam variables: this estimate is pointwise and needs no sampling coupling.

Pair each host-half site in the original 4 row expectation by its shared half—00 with 01 and 11 with 10 on one side, 00 with 10 and 11 with 01 on the other. Both pairs use their **own** native seam laws; pointwise bound above remains under arbitrary separate averaging. Therefore actual bulk count contributions cancel up to an exponential penetration profile, with total absolute signed count per unit \(\log\mu\) at most \(C N^3\min\{N,\mu^{-1}(1+\log(1/\mu))\}\) by summing the sitewise cap across the two cuts. This is genuine original conditioned bulk cancellation and removes topological odd count exactly. It does not give the necessary signed low-mass estimate: at physical \(\mu\asymp N^{-1}\) the penetration is macroscopic, this bound becomes volume-scale, and the even near-cut plus original gauge-covariance terms remain. No coefficient monotonicity or full continuum sign asserted.

## Removing the penetration logarithm with a geometric resolvent identity

The previous pointwise estimate can be strengthened without identifying the seam measures. Write \(h=\mu/\sqrt{1-\mu^2}\), and take the self-adjoint Dirac dilation \(\mathcal H\) of \(D_0\). Its squared resolvent has the \(A_+\) block, and
\[
 B_+(\mu)=\frac{1}{1-\mu^2}
 \left[ \frac{h}{2i}\big((\mathcal H-ih)^{-1}-(\mathcal H+ih)^{-1}\big)-\mu^2 I\right]_{A_+}.
\]
Consider two actual histories sharing the host half, and a site \(x\) at distance \(r\) from changed links. For \(hr\le C\) the trivial diagonal bound suffices. Otherwise put \(w=\lceil 1/h\rceil\). Choose a scalar cutoff \(\chi=1\) in the ball about \(x\) of radius \(r-3w\), taper it to zero over width \(w\), and let \(\chi=0\) beyond \(r-2w\). Choose \(hr>C\) so the inner ball exists. In particular \(\chi\) stays at distance at least \(2w\) from actual changed links and \(\operatorname{Lip}\chi\le C/w\). In either imaginary sign, write \(R=(\mathcal H\mp ih)^{-1}\), \(R'=(\mathcal H'\mp ih)^{-1}\) and use
\[
 R\chi-\chi R'=R(\chi\mathcal H'-\mathcal H\chi)R',
 \qquad
 \chi\mathcal H'-\mathcal H\chi=[\chi,\mathcal H]+\chi(\mathcal H'-\mathcal H).
\]
The gapped Wilson sign difference bound and the support of \(\chi\) make the second insertion \(O(e^{-cw})\), with no volume penalty. For the first insertion restrict to an enlarged transition annulus (one additional width \(w/2\)); its norm is \(C/w\) by the exponential kernel Schur bound with the Lipschitz factor. The omitted commutator has norm \(Ce^{-cw}\) by exponential locality. On the annulus, each resolvent leg from \(x\) has weighted tail \(Ch^{-1}e^{-ch(r-4w)}\). The prefactor \(h\) in the normalized imaginary resolvent thus leaves a bounded constant in front of the annulus contribution. The error insertions alone would give \(Ch^{-1}e^{-cw}\); to retain decay for arbitrarily large \(r\), split the kernels by distance from \(x\): on legs within radius \(r/2\) the commutator vanishes, and the actual Wilson sign difference is \(Ce^{-cr}\) by its two-leg localization. For all other errors at least one leg contributes \(Ch^{-1}e^{-chr/2}\). Consequently the full bounded-rank diagonal difference is \(Ce^{-c'hr}\), uniformly. All bounds are between the original two endpoints, not a path of interpolated gauge fields.

Summing on the actual two AP cuts now gives
\[
 \left|\mu\,\ell_\partial'(\mu)\right|\le C N^3\min\{N,\mu^{-1}\}.
\]
This removes the logarithm from the local comparison but still becomes volume-scale at the physical \(1/N\) mass. In its use of the chiral mass marks it invokes no negative gauge covariance and does not prove the needed low-frequency sign.
