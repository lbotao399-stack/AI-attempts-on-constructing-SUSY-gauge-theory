# B02: unmarked deleted-Pfaffian normalization grows on the original law

Use the original adjoint overlap \(D_m=mI+(1-m)D\), \(m=c_*/N\), both AP cuts, the whole strict positive-type collar, and \(\beta=4\log N\). Let \(p_m=|\operatorname{Pf}(CD_m)|\), and write \(E_m\) for the same gauge probability with density proportional to \(p_m\). Use the established original-law upper bound on every oriented plaquette's mean deficit, \(\epsilon=C_0\log\beta/\beta\). A bound uniform in orientation follows by positivity and translation symmetry of each orientation from the total action bound. This proof does not treat the law after cofactor deletion as the original law.

Let \(s_1\le\cdots\le s_d\) be the full singular list, with multiplicity, and define the deleted absolute weight for \(r\) skew pairs by \(p_m^{(r)}=p_m/(\prod_{j=1}^{2r}s_j)^{1/2}\). Paired singular multiplicities of \(CD_m\) follow from skew Takagi factorization and unitary \(C\). The convention covers a smallest nonreal quartet with \(r=2\) and also covers real modes without imposing a quartet.

**Result.** For constants independent of the cutoff, and all sufficiently large \(N\), there are at least \(cN^4\epsilon\) singular values at most \(C\epsilon^{1/4}\) with probability at least \(1/2\) on the original law. Consequently for \(1\le 2r\le cN^4\epsilon\),
\[
 \frac{\int p_m^{(r)}\,d\mu_{\rm collar,Wilson}}{\int p_m\,d\mu_{\rm collar,Wilson}}
 \ge \tfrac12(C\epsilon^{1/4})^{-r}.
\]
In particular the unmarked two-pair deletion needed by the raw exterior-gap estimate grows at least as \(c\sqrt{\beta/\log\beta}\).

**Proof.** Pack \(M\ge c_1(N/L)^4\) deterministic interior boxes of side \(L\asymp\epsilon^{-1/4}\) with disjoint one-link halos away from the AP seam. In each box, choose ordered axial paths to a root. Comparing the paths from the two endpoints of a link crosses a strip of at most \(3L+O(1)\) elementary plaquettes: move the edge step past the later-coordinate segments of the path, one adjacent step at a time. Each plaquette is conjugated by a unitary transport. The triangle inequality for the telescoping product, followed by Cauchy–Schwarz in the strip, gives \(E_m\|U'_e-I\|^2\le CL^2\epsilon\) for the transformed adjoint link. This uses only first plaquette moments, not independent strips. Undo the local gauges on normalized smooth scalar bumps in fixed spin/color directions to obtain an orthonormal family \(\psi_j(U)\). For \(A=D_W-1\) the free \(A+I\) and \(A^\dagger+I\) applied to a bump are \(O(L^{-1})\); the Wilson difference stencil and the previous mean bound then give
\[
 E_m(\|(A+I)\psi_j\|^2+\|(A^\dagger+I)\psi_j\|^2)\le C(L^{-2}+L^2\epsilon)=C\Delta.
\]
The estimate holds for each deterministic box without approximating an AP seam.

To pass from these local trials to overlap, let \(H=(A^\dagger A)^{1/2}\) and \(V=AH^{-1}\). The uniform actual collar gap and bounded stencil ensure the polar unitary exists, and
\[
 (I+V)\psi=(A+I)\psi+V(I-H)\psi,\qquad
 (H+I)(H-I)=A^\dagger(A+I)-(A^\dagger+I).
\]
Here \(I+V=2D\). Since \(\|(H+I)^{-1}\|\le1\), this bounds \(\|D\psi\|\le C(\|(A+I)\psi\|+\|(A^\dagger+I)\psi\|)\) on *any* vector.

Call a box good when its two squared residuals sum to at most \(8C\Delta\). The expected bad count is at most \(M/8\), hence with probability at least \(3/4\) the good count is at least \(M/2\). The two Wilson residuals separately have disjoint supports across boxes. Thus on the span of the good bumps the operator norm of \(D_m\) is at most \(C(\sqrt\Delta+m)\le C'\epsilon^{1/4}\). No disjointness of the overlap images is assumed. The singular-value min–max proves the count. On the event every one of the smallest \(2r\) factors is at most \(C'\epsilon^{1/4}\); averaging the inverse product gives the stated ratio.

This rules out a bounded *unmarked* deleted weight on the native law, even at two pairs. The scale \(\epsilon^{1/4}\) does not resolve actual long-distance propagation at \(1/N\); a smooth-cut marked cofactor can still contain compensating low-direction overlaps. No reflection or score gate is claimed.
