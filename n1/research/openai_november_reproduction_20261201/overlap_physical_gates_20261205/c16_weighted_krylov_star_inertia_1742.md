# C16 fixed weighted Krylov output and finite inertia test

Partial anchored comparison. Fix a private-link rotation cap of radius \(r\) about an actual admitted gauge field. Let \(H_0,H_R\) be the original Wilson kernels, with uniform gap \(g>0\). All changes \(\Delta H_R\) have input and output supported on the same site projection \(P_S\), and \(\|\Delta H_R\|\le Cr\). Write \(J(x)=e^{-a d(x,S)}\) for a fixed small \(a>0\), including spin and color. One common output subspace, independent of the cap parameter, is
\[
 {\cal K}_k=\gamma_5\,\sum_{j=0}^{2k+1} H_0^j\operatorname{Ran}P_S,\qquad
 \dim{\cal K}_k\le (2k+2)\operatorname{rank}P_S.
\]
Let \(P\) be its orthogonal projection. This improves a volume-of-neighborhood deletion of order \(\log^4(1/r)\) to a fixed output deletion of order \(\log(1/r)\) for bounded private support.

**Weighted estimate.** In the difference of sign resolvents, expand the left free-of-cap resolvent
\[
 (H_0-it)^{-1}
 =\frac{H_0+it}{M^2+t^2}\sum_{j=0}^k
 \left(\frac{M^2-H_0^2}{M^2+t^2}\right)^j+\mathcal R_k(t),
 \qquad \|\mathcal R_k(t)\|\le
 \frac{\rho^{k+1}}{\sqrt{g^2+t^2}},\quad \rho=1-g^2/M^2.
\]
Here \(M\) dominates the kernel norms. The series lives in the fixed Krylov span when applied to \(\operatorname{Ran}P_S\). For the right resolvent, conjugation by \(J\) and sufficiently small \(a\) shows \(\|P_S(H_R-it)^{-1}u\|\le C\|Ju\|/\sqrt{g^2+t^2}\): \(P_SJ=P_S\), and moving \(J\) to the resolvent changes the finite-range kernel by a bounded perturbation of norm \(<g/2\). Integrating the product gives
\[
 \|(1-P)(D_R-D_0)u\|\le Cr\rho^k\|Ju\|.
\]
Using absolute exponential operator error without this input weight would not pay a relative-port argument when the actual soft amplitude shrinks with volume.

**Exact inertia.** Let \(T=D_0^\dagger D_0+T_{\rm fix}\) with \(T_{\rm fix}\succeq0\) containing actual fixed row energies and any baseline additions, and \(C=PD_0\). Apply the output contraction \(W_\eta=(1-P)+\sqrt{\eta}P\), \(0\le\eta\le1\). Then
\(T_\eta=T-(1-\eta)C^\dagger C\). For any real \(\lambda\notin\sigma(T)\), Sylvester inertia of the block matrix with diagonal \(T-\lambda,I_{\cal K}\) and off-diagonal \(\sqrt{1-\eta}\,C\) gives the exact count
\[
 \#\{\sigma(T_\eta)<\lambda\}
 = \#\{\sigma(T)<\lambda\}
   + n_-\!\left[I_{\cal K}-(1-\eta)C(T-\lambda)^{-1}C^\dagger\right].
\]
The notation counts ordinary Hermitian eigenvalues with the multiplicities of the chosen field. A strict upper bound on the corresponding high-energy leverage suffices to avoid additional low directions: the part of \(C(T-\lambda)^{-1}C^\dagger\) coming from eigenvalues below \(\lambda\) is nonpositive. For \(\eta>0\), \(T_\eta\succeq\eta T\) preserves the exact kernel, but it need not preserve a fixed positive spectral gap.

The perturbed weighted baseline obeys \(\|W_\eta(D_R-D_0)u\|\le Cr(\rho^k+\sqrt\eta)\|Ju\|\). Choosing parameters so this is \(o(r^3)\|Ju\|\) enables comparison to a two-star \(r^3\) singular margin **if** an independently uniform weighted port estimate holds for \(T_\eta\)'s complement and the original star rows see the resulting low space. The crude \(T_\eta\succeq\eta T\) only gives a port constant inflated by \(\eta^{-1/2}\); shrinking \(\eta\) alone then cannot absorb \(r\sqrt\eta\) against the weakened relative witness. The required native control is the finite leverage test and weighted port estimate, along with true private row support. None is inferred from exact kernel preservation.
