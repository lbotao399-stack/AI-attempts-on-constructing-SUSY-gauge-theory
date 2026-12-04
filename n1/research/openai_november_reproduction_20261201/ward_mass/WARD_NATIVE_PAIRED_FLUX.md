# A degree-controlled original-Wilson divergence flux on a physical pair

Keep the complete undivided raw signed contrast \(C\), original AP seam, oriented Pfaffian and exact source contractions in the [nine contrast tests](WARD_NATIVE_DIVERGENCE_SIX_READS.md). Freeze all links outside one neighboring physical temporal pair of spatial links \(u,v\in S^3\). After the constant Haar-preserving rotations of [the pair construction](WARD_NATIVE_PAIRED_GREEN_HAAR_FIBER.md), its actual gauge weight is \(e^\phi\) up to a positive exterior factor, where
\[
 \phi=a\cdot u+b\cdot v+\beta u\cdot v,\qquad |a|,|b|\le5\beta .
\]
Treat \(\phi\) and \(C\) as real polynomials on the product spheres; \(C\) can have either sign, and includes every frozen factor. This works as a flux trial at the **original** weight, not as replacement by a truncated gauge law in the Ward identity.

Write \(D_i\) for the three unit quaternion left-invariant derivatives on each sphere (six in all), \(\Delta=\sum_iD_i^2\), \(\nabla=(D_i)_i\), and \(\mathfrak D_\phi J=\sum_i[D_iJ_i+(D_i\phi)J_i]\). Product Haar \(H\) gives \(H[e^\phi\mathfrak D_\phi J]=0\) exactly. Having independent flux components rather than assuming \(J=\nabla g\) is useful: multiplication by a polynomial approximation to \(e^{-\phi}\) below then needs no interacting Poisson solver.

Take \(p_k=\sum_{j=0}^k\phi^j/j!\), \(q_k=\sum_{j=0}^k(-\phi)^j/j!\) for \(k\ge1\), assuming \(p_k>0\) on the pair as ensured below. Set
\[
 \widehat c=\frac{H[p_k C]}{H[p_k]},\qquad
 P=p_k(C-\widehat c),\qquad K=\deg(C)+2k.
\]
The two moments are exact spherical polynomial moments, with one common pair field. This \(\widehat c\) does not divide by a conditional signed Pfaffian. Let \(\Lambda_K\) be the distinct nonzero \(\lambda_{nm}=n(n+2)+m(m+2)\) for \(n+m\le K\). The rational polynomial
\[
 F_K(z)=\frac{1-\prod_{\lambda\in\Lambda_K}(1+z/\lambda)}{z}
\]
has no pole. On restricted polynomials of total degree at most \(K\), \(\prod_{\lambda}(1+\Delta/\lambda)\) is exactly projection onto constants by product spherical harmonics. Thus \(f=F_K(\Delta)P\) is an explicit polynomial with \(\Delta f=P\). Numerically one may use the individual product harmonics divided by \(-\lambda_{nm}\) instead of the large interpolation coefficients. The six tangential components \(J=q_k\nabla f\) then satisfy the exact residual identity
\[
 C-\mathfrak D_\phi J-\widehat c
 =(1-q_kp_k)(C-\widehat c)
 -\frac{(-\phi)^k}{k!}\,\nabla\phi\cdot\nabla f .
\]
The derivative remainder is especially simple because \(q_k'+q_k=(-\phi)^k/k!\), with prime denoting the derivative with respect to the scalar \(\phi\).

## Explicit certificate using the actual conditional raw fluctuations

Let \(B\ge \|\phi\|_\infty\), \(G\ge\|\nabla\phi\|_\infty\); the original pair permits \(B=11\beta\), \(G=12\beta\). Put \(E=e^B\), \(\delta=EB^{k+1}/(k+1)!\), \(d_j=\sum_{n+m\le j}(n+1)^2(m+1)^2\), and \(M=\|C-\widehat c\|_{L^2(H)}\). The weighted delta on this one fiber can be certified against the **actual** conditional pure Wilson RMS if preferred: if \(\nu\propto e^\phi H\), then \(M\le E\|C-\widehat c\|_{L^2(\nu)}\) by the exact density bound. Both moments retain orientation at every field, including zeros of the updated Pfaffian.

Taylor's theorem gives \(|p_k-e^\phi|,|q_k-e^{-\phi}|\le\delta\), hence \(p_k>0\) for \(\delta<E^{-1}\), and \(|1-q_kp_k|\le 2E\delta+\delta^2\). The spherical addition theorem gives \(\|C-\widehat c\|_\infty\le\sqrt{d_D}M\), \(D=\deg C\). It also gives \(\|\nabla f\|_\infty\le\sqrt{d_K/3}\,(E+\delta)M\): for an orthonormal basis of an \((n,m)\) block the summed squared gradients are constant by rotational invariance and have Haar integral \(\lambda_{nm}(n+1)^2(m+1)^2\); apply Cauchy–Schwarz to the expansion of \(f\), using \(\lambda_{nm}\ge3\) on its nonzero modes. Consequently
\[
 \|C-\mathfrak D_\phi J-\widehat c\|_\infty
 \le
 \left[(2E\delta+\delta^2)\sqrt{d_D}
 +G\frac{B^k}{k!}\sqrt{d_K/3}\,(E+\delta)\right] M
 =: \mathcal E_k M .
\]
In particular \(\widehat c\pm\mathcal E_k M\) bracket the true original conditional gauge average. Equally importantly, they bracket the divergence-corrected polynomial **pointwise** on the entire pair. The bound is homogeneous in the actual raw mark. It therefore does not replace a propagated signal by a convenient external Pfaffian or Gaussian scale. For any polynomial target \(\mathcal E_k\le N^{-Q}\), if \(D\) grows at most polynomially, choose \(k=\lceil c_Q\log N\rceil\) with sufficiently large \(c_Q\): \(k!\ge(k/e)^k\), \(B=44\log N\), and \(d_j\le(j+1)^6\). Lower and upper rational enclosures for \(\beta\), \(E\) and square roots can be used in the bound. Nothing here bounds the ratio of the conditional fluctuation or its exterior average to a signed, possibly exponentially small target.

All coefficients of the trial and \(\widehat c\) can be lifted into the exterior certificate by the one scalar equation \(H[p_k]\widehat c=H[p_k C]\), with a hard positive lower bound on \(H[p_k]\), and division-free polynomial gate equalities for tangential derivatives; no chart omits updated-singular links. Coefficients depending on the exterior are legitimate because no derivative acts on those links. The pair generator is a conditional mean-zero correction even if the exterior distribution couples all blocks. One can compute the pair RMS by the [exact same-field Gram](WARD_NATIVE_PAIRED_DISK_GRAM.md); independent numerator histories are still multiplied **after** exterior integration. The decisive remaining quantity is the original exterior mean (or a rigorous lower bound on it) at the propagated scale. This gives a bounded-degree local flux algorithm, not a uniform sign assertion or an exterior algorithm.

[Exact replay](check_ward_native_paired_flux.mjs).
