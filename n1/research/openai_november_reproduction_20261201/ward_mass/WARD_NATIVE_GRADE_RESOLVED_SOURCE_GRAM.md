# Grade-resolved native positive-mass cofactor Gram

Use the actual Wilson–Majorana operator \(D_z=D_0+zI\), \(|z|\le b\), with the same original AP seam, oriented charge transpose, and positive vacuum \(p_b(U)\) as in ward_positive_mass_coefficients and WARD_NATIVE_COMPLEX_DISK_SOURCE_GRAM. Write \(X=D_z^\dagger D_z,\ Y=D_{\bar z}^\dagger D_{\bar z}\), \(Q=D_b^\dagger D_b\). Then \(X,Y\) are isospectral by the pinned \(\gamma_5\) identity, and
\[
 Q\succeq(X+Y)/2
\]
by the original accretive Wilson real part \(W_U=\operatorname{Re}D_0\succeq0\). For a complementary Pfaffian \(c_I(z,U)\), the positive-disk estimate actually holds **separately in each exterior grade**:
\[
 \sum_{|I|=2k}|c_I(z,U)|^2
 \ \le\ \sum_{|I|=2k}|c_I(b,U)|^2.
\tag{1}
\]
This conclusion does not follow merely from the pointwise generating-function bound for positive variable: polynomial inequalities on nonnegative reals do not imply coefficientwise inequalities.

## Proof at the native field

Let \(2n\) be the actual Dirac matrix dimension. Both \(X\) and \(Q\) have doubled skew singular eigenvalues, since the skew operator is \(CD_z\) with unitary \(C\). Denote their one-per-pair eigenvalues by \(x_1\le\cdots\le x_n\) and \(q_1\le\cdots\le q_n\). For each \(j\), the sum of the \(2j\) smallest eigenvalues is the minimum of \(\operatorname{Tr}(P H)\) over orthogonal projections of rank \(2j\). Hence the sum for \(Q\) dominates that for \((X+Y)/2\), which is at least the average of the sums for \(X,Y\). Dividing by two gives \(\sum_{i\le j}(q_i-x_i)\ge0\). No pairing of the intermediate matrix \((X+Y)/2\) is required.

For any elementary symmetric \(e_\ell\), along the line joining \(x\) to \(q\) the coordinates \(z_i(t)\) stay nonnegative and ascending. Its partial derivatives \(g_i=\partial_i e_\ell(z(t))\) are nonnegative and decreasing in the index:
\[
 g_i-g_{i+1}
 =(z_{i+1}-z_i)e_{\ell-2}(z\text{ with }i,i+1\text{ removed})\ge0
\]
for \(\ell\ge2\); \(\ell=0,1\) are immediate. Thus with \(s_i=\sum_{j\le i}(q_j-x_j)\),
\[
 \frac{d}{dt}e_\ell(z(t))=\sum_{i<n}(g_i-g_{i+1})s_i+g_n s_n\ge0.
\]
The grade-\(2k\) complementary Pfaffian squared norm is \(e_{n-k}\) of the paired eigenvalues by skew unitary normal form (take that degree in the exact exterior norm generating identity). This proves (1), including complex singular points and zero eigenvalues. In positive-reference units the certified radius is
\[
 C_k(U)=\left[e_k(q_1^{-1},\ldots,q_n^{-1})\right]^{1/2},
\tag{2}
\]
because \(\prod_i q_i=p_b(U)^2\). For \(k=0\) the radius is exactly one, and for \(k=1\), \(C_1^2=\frac12\operatorname{Tr}(D_b^\dagger D_b)^{-1}\), with no all-grade determinant factor.

## Same-reference Ward cap and a geometric bound on the grade radius

If all tape rows are fixed grade \(2k\), set \(A_{jI}=C_k f_{jI}\) on that grade and use the bounded Hilbert vector \(g_I=c_I(z,U)/(p_b C_k)\). With the original positive Wilson reference \(\mu_b\), the earlier argument gives \(G=\int AA^\dagger d\mu_b,\ LL^\dagger=G\) and disk bound \(\lVert L^TBL\rVert_{\mathrm{op}}\) for the actual unmodified two-independent-history quadratic. If several grades occur, each gives its own Gram; use the sum of their centered ellipsoids, or any valid outer ellipsoid. For example for fixed positive \(\rho_k\) summing to one, the sum is in the ellipsoid of \(G_+=\sum G_k/\rho_k\) by weighted Cauchy–Schwarz. Explicit mass dependence of ordered coefficient rows still needs the actual analytic monomial factors; it is not silently discarded. Signed tape cancellations can be performed before computing this Gram. There is no implied statistical estimate of \(\mu_b\).

Ordered singular values of \(D_b\) are bounded below by the corresponding ordered eigenvalues of \(W_U+b\): on the spectral subspace of \(W_U\) above an eigenvalue \(w\), \(\|D_bv\|\|v\|\ge\operatorname{Re}\langle v,D_bv\rangle\ge(w+b)\|v\|^2\), then use the singular-value min–max. Consequently
\[
 C_k^2\le\frac1{k!}\left(\frac12\operatorname{Tr}(W_U+b)^{-2}\right)^k.
\]
The true \(W_U\) is the covariant nearest-neighbor Wilson Laplacian. Expand its heat kernel using the positive scalar walk weights and the original orthogonal adjoint path transport, with its AP signs. For a closed path the trace is at most the corresponding scalar weight times fixed spin-color multiplicity, so \(\operatorname{Tr}e^{-tW_U}\le 12\operatorname{Tr}e^{-tW_{\rm scalar,per}}\); the periodic boundary is only the dominating scalar comparator. In dimension four the latter trace is at most \(C[V(1+t)^{-2}+1]\): factor the Fourier sum into four one-dimensional sums, each \(\lesssim 1+N/\sqrt{1+t}\) by \(1-\cos k\gtrsim k^2\) on the centered mesh. Integrate \(t e^{-bt}\) against this bound. For \(0<b\le1\) this gives uniformly
\[
 C_k(U)^2\ \le\ \frac{C^k}{k!}\,[V\log(2+b^{-1})+b^{-2}]^k .
\]
The AP theory, native measure and exact source mark are unchanged; no covariant commutativity, weak orientation, continuum gap, or thermal simplification was assumed. This removes the all-grade uplift on a fixed-grade tape and improves the crude \(\binom nk b^{-2k}\) control at small \(b\) on appropriate volume scales. Compare independently against the decomposable/exterior nuclear source norm, which need not be worse than the Gram in any particular native case. No physical integrated Gram, jet, heavy sign, or scoring gate is measured here.