# B08.5: Fisher-information mixing of a noncentral temporal-link law

This lemma gives a genuine all-spin estimate using average square-root gradients, not a uniform lower density or pointwise \(\nabla\log p\). It permits zeros in the density. It applies to individual reference factors on conditionally independent retained time links; it does not make the true Pfaffian/anchor residual factorize or bound its Hellinger error.

Let \(dg\) be normalized Haar on unit quaternions \(G=SU(2)=S^3\), with the round radius-one metric. Let \(p\) be a probability density, \(\sqrt p\in H^1(G)\), and \(I=4\|\nabla\sqrt p\|_2^2\). For the spin-\(j/2\) unitary representation, \(j=1,2,\ldots\), write \(A_j=\int p(g)\rho_j(g)\,dg\), \(\lambda_j=j(j+2)\) and \(r=(1+\sqrt I)^{-1}\). There is an absolute \(c>0\) with
\[
 1-\|A_j\|_{\mathrm{op}}^2\ge c\min\{\lambda_j r^2,1\},\qquad
 \|A_j\|_{\mathrm{op}}\le \sqrt{I/\lambda_j}.
\]
The right bound is only useful at higher spin; \(A_j\) is always a contraction.

## Shared-density proof of the gap

For every \(h\) at distance at most \(r\), right translation \(g\mapsto gh\) and integration along the corresponding bi-invariant geodesic give
\[
 \|\sqrt{p(\,\cdot\, h)}-\sqrt p\|_2\le d(h,1)\sqrt I/2.
\]
First prove this for smooth square roots by the fundamental theorem and the \(L^2\) norm of the translated gradient, then approximate in \(H^1\); the densities and the shift overlap converge in \(L^1\). By Cauchy--Schwarz the total variation distance is no greater than this square-root distance. Hence \(q_h(g)=\min(p(g),p(gh))\) has total mass at least \(1/2\).

For a unit vector \(v\) let \(m=A_j v\). The two orientations share \(q_h\), so
\[
 \begin{split}
 \left(\int q_h\right)\|(\rho_j(h)-I)v\|^2
 &\le2\int q_h(g)
  \big(\|\rho_j(g)v-m\|^2+\|\rho_j(gh)v-m\|^2\big)\,dg\\
 &\le4(1-\|m\|^2).
 \end{split}
\]
No comparison of p to a reference at its zeros is needed. Average \(h\) uniformly in the central metric ball of radius \(r\). Its Fourier coefficient is \(\kappa_j I\) and
\(\mathbb E_h\|(\rho_j(h)-I)v\|^2=2(1-\kappa_j)\). To bound \(1-\kappa_j\), use the average of \(\cos((j-2a)\theta)\), \(0\le a\le j\), for the normalized character. If \(jr\le1\), use \(1-\cos x\gtrsim x^2\), the exact frequency-square mean \(j(j+2)/3\) and the shell \(r/2\le\theta\le r\) of fixed positive probability. If \(1<jr\le8\), use a fixed smaller shell \(\theta\in[r/20,r/10]\), with fixed positive Haar-ball proportion, and the same Taylor bound. If \(jr>8\), the explicit character bound \(1/((j+1)\sin\theta)\) on \([r/2,r]\) is bounded away from one because \(r\le1\); it supplies a fixed gap. This proves the first bound and shows how it saturates at spin \(j\) of order \(\sqrt{1+I}\).

## High spins and an endpoint consequence

In the distributional sense \(p\in W^{1,1}\) and \(\int |\nabla p|\le\sqrt I\). For a unit-vector matrix coefficient \(\phi(g)=\langle u,\rho_j(g)v\rangle\), we have \(-\Delta\phi=\lambda_j\phi\) and \(|\nabla\phi|\le\sqrt{\lambda_j}\) pointwise, the latter by the representation Casimir and Cauchy--Schwarz on the three directional matrices. Integration by parts gives the second Fourier bound. Separately the three-dimensional Sobolev bound \(\|\sqrt p\|_6\le C(1+\sqrt I)\), followed by \(L^1\)-\(L^3\) interpolation of \(p\), gives \(\|p\|_2\le C(1+I)^{3/4}\).

Now take \(n\) independent (possibly noncentral and distinct) retained temporal-link factors with deterministic intervening links, under a true fixed exterior. If at least \(s\ge2\) factors obey \(I_\ell\le I_*\), then all-spin contraction per good factor is at least \(c/(1+I_*)\). Inserting deterministic unitary rotations does not affect it. The first and last good factors cost at most \(C(1+I_*)^{3/4}\) each in an \(L^2\) sandwich, other factors are probability contractions, and the Polyakov endpoint density differs from Haar pointwise by at most
\[
 C(1+I_*)^{3/2}\exp[-c(s-2)/(1+I_*)] .
\]
The good set can be an exterior-dependent deterministic choice, or one only counts enough such factors; do not choose good indices from the sampled future retained-link values. Within a product-reference Hoeffding bridge one can put the inverse degree weights on this good-coordinate subset and leave other coordinates unprojected; state the resulting remainder relative to those actual retained good coordinates. With \(I_*=O(\beta)\) this recovers the faster full-column scale; a global bound \(I_*=O(\beta^2)\) still has no power-of-\(N\) minorization loss. These are sufficient conditional reference estimates only. The native absorbed hard factor must supply its actual linkwise Fisher information (or enough good factors), and after absorption the true soft/anchor/shell Hellinger suppliers remain independent. No ambient measure, sign, or score conclusion follows from this lemma alone.

A sharp support indicator need not have an H¹ square root. A collar-restricted reference must actually have the stated energy (for example through a compatible smooth taper) or use a separate comparison. No Fisher bound on an abruptly cut density is asserted.
