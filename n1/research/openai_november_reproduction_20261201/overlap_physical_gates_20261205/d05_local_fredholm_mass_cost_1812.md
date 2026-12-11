# A polynomial positive-mass cost criterion for a charged patch

This is an endpoint comparison to a free nonresonant AP exterior (or another exterior with the stated weighted Green bounds), not a claim of original-gauge prevalence or profile visibility.

Let \(D_0\) be the neutral free AP overlap, invertible on each finite lattice, and \(D_*=D_0+\chi B\chi\) be the overlap with a fixed supported link patch. Here \(\chi=e^{-a d(\cdot,S)}\) and \(B\) is uniformly bounded, which follows from the two-sided weighted sign-resolvent formula at the uniformly gapped Wilson endpoints. Put \(G_m=\chi D_{0,m}^{-1}\chi\), \(K_m=I+(1-m)G_m B\). Sylvester's identity gives
\[
 \frac{|\operatorname{Pf}(CD_{*,m})|^2}{|\operatorname{Pf}(CD_{0,m})|^2}
 =|\det K_m|.
\]
In four dimensions, \(\|G_m\|_1,\|\partial_m G_m\|_1,\|\partial_m^2 G_m\|_1\le C\) for \(0\le m\le 1/2\), with a constant depending on the finite support, not volume. This uses normality and Fourier diagonalization of \(D_0\): since \(\sigma(D_{0,m})\ge c\sigma(D_0)\) and \(\|I-D_0\|\le1\), the \(j\)-th derivative has Fourier singular majorant \(C_j\sigma(D_0)^{-1-j}\). Split its polar absolute value into square roots on the two sides, then use the two weighted Hilbert–Schmidt norms; \(\operatorname{Tr}(\chi\,|D_0|^{-1-j}\chi)\le C\) follows from \(\sum_x\chi(x)^2=O(1)\) and the free AP Fourier sum divided by \(V\). The sums converge uniformly by four-dimensional shell counting for \(j\le2\). The same inverse-square bound gives \(\|D_0^{-1}\chi\|,\|(D_0^\dagger)^{-1}\chi\|\le C\).

Let \(q\) be the **complex** nullity of \(D_*\). The right and left kernels of \(K_0\) have dimension \(q\). For a right kernel vector \(\xi\) put \(\psi=-D_0^{-1}\chi B\xi\), so \(\xi=\chi\psi\) and \(D_*\psi=0\). For a left kernel vector \(v\) put \(\phi=-D_0^{-\dagger}\chi v\), so \(v=B^\dagger\chi\phi\) and \(D_*^\dagger\phi=0\). Normality of \(D_*\) makes these the same physical kernel. The maps and their inverses on these spaces are uniformly bounded. Differentiating the actual affine mass insertion gives
\[
  K'_0=-\chi D_0^{-2}\chi B,\qquad
  \langle v,K'_0 \xi\rangle=-\langle\phi,\psi\rangle .
\]
Thus the derivative compressed between the exact right and left kernel spaces is uniformly nonsingular: it is the physical kernel inner product in two uniformly conditioned identifications. This excludes a higher-order mass zero from the kernel itself.

The trace-class estimates and \(q\) exact null directions first give the uniform upper \(|\det K_m|\le C(Cm)^q\): the \(q\) smallest singular values are \(O(m)\) by min–max and the product of the remaining factors is at most \(\exp(\|K_m-I\|_1)\), from \(s_j(I+A)\le1+s_j(A)\). **If**, in addition, the smallest nonzero singular value of \(K_0\) is uniformly bounded below and \(q\) is fixed, then \(|\det K_m|\asymp m^q\) for all sufficiently small positive \(m\). Indeed, Schur reduction across the true left and right null spaces has soft block \(m K'_0|_{\rm null}+O(m^2)\). For the hard factor, uniform hard singular floor and summability of singular deviations from \(1\) bound the log product: \(\sum_j|s_j(K_0)-1|\le\|K_0-I\|_1\), and the same trace perturbation bound applies to the hard compression at \(m>0\). Equivalently one may identify the left and right null complements unitarily and use absolute determinants. Consequently an exact minimal charged patch (\(q=4\)) with this additional Fredholm complement conditioning pays a physical Pfaffian weight of order \(m^2\), rather than only the generic two-endpoint lower \(\exp[-O(\log^2(1/m))]\).

The missing complement bound excludes extra soft resonances in the local Fredholm matrix. Knowing only its finite-volume index is not enough. A concrete sufficient route for a fixed patch is trace/norm convergence of the weighted finite-volume operators and exact limiting nullity \(q\); then the uniform finite \(q\)-kernel count and singular min–max supply the hard floor. Neither that limiting nullity for a repository-native patch nor integration over genuine rough exteriors is asserted. A microscopic core in a free exterior also has a separate separated-profile visibility loss.
