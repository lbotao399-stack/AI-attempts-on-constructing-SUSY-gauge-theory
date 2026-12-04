# One-dimensional native paired Green contraction for the complete same-field Gram

This extends WARD_NATIVE_PAIRED_GREEN_HAAR_FIBER.md for a shared physical two-link pair. Freeze the exterior; retain the native AP seam and every oriented raw Pfaffian/cofactor/source factor in \(A_i(u,v)\). All \(1,A_i,A_iA_j\) are integrated under **one** original pure Wilson weight on the pair, not the square of that weight and not independent pair copies. The compressed skew-bordered Pfaffian or the direct Grassmann definition supplies the mark polynomials, even across singular updated fields. Vacuum and all masses at common coupling can be included in the raw vector.

With \(z=uv^{-1}, q=v,\lambda=L_z^Ta+b\), expand the requested polynomial as \(\sum_\alpha P_\alpha(z)q^\alpha\) and put \(F(s)=\sum_{n\ge0}s^n/(4^n n!(n+1)!)\). The \(q\) integral is exactly \(\sum_\alpha P_\alpha(z)\partial_\lambda^\alpha F(|\lambda|^2)\), including at zero. Repeated chain rule puts it in \(\sum_m H_m(z)F^{(m)}(s(z))\) with polynomial \(H_m\), since \(\lambda\) is affine and \(s(z)=|\lambda|^2=|a|^2+|b|^2+2a\cdot L_zb\) is affine. Choose \(x=z_0\), and rotate the remaining three coordinates so that \(y\) is along the spatial coefficient of \(s\). A zero spatial coefficient permits any axis. Then \(s=s_0+s_1x+s_2y\).

The Haar projection onto \((x,y)\) is uniform \(dx\,dy/\pi\) on the unit disk; at fixed \((x,y)\) the remaining two coordinates are uniform on the circle of radius \(\sqrt{1-x^2-y^2}\). Odds vanish and powers \(2p,2q\) give exactly
\[
 (1-x^2-y^2)^{p+q}\frac{(2p)!(2q)!}{4^{p+q}p!q!(p+q)!}.
\]
Truncate each \(F^{(m)}\), expand the finite powers in the single affine scalar, and apply this azimuth average. The \(y\) integral of \(x^i y^{2v}(1-x^2-y^2)^h\) is then
\[
 x^i(1-x^2)^{v+h+1/2}B(v+1/2,h+1),
\]
and odd powers vanish. Thus the only surviving numerical moment family is \(\pi^{-1}\int_{-1}^1 W(x)x^i(1-x^2)^{j+1/2}\,dx\), despite the two staples having unrelated axes. For full original \(W=e^{\beta x}\), these are order-\(i\) derivatives in \(\beta\) of \(\Gamma(j+3/2)(2/\beta)^{j+1}I_{j+1}(\beta)/\sqrt\pi\), by termwise integrating the even Taylor series. A central cap restricts the same integral. Separate endpoint masks on \(q\) or \(L_zq\) have not been made central and need a different contraction.

For a positive central cut \(W\), \(Z_W=\int W\,dH\), and \(S=(|a|+|b|)^2\), the series \(F^{(m)}(s)=\sum_{n\ge0}s^n/[4^{n+m}n!(n+m+1)!]\) truncated at \(K\) has remainder between zero and
\[
 E_m=\frac{S^{K+1}}{4^{K+1+m}(K+1)!(K+m+2)!}\frac{1}{1-\rho_m},
 \qquad \rho_m=\frac{S}{4(K+2)(K+m+3)}<1 .
\]
Use absolute raw contraction error \(Z_W\sum_m\|H_m\|_\infty E_m\) (sphere polynomial coefficient \(\ell^1\) suffices). Bound positive components of a signed cut difference separately. Enclose radial quadratures and exterior polynomial coefficients separately when inexact. Apply this to a raw linear combination and its square for a directional covariance estimate. The scalar block pure-Wilson partition is used only for conditional normalization. Native physical ratios use the **original oriented vacuum after exterior integration**; divide by no fieldwise or conditional fermion determinant. The independent-history Ward determinant uses independently exterior-averaged rows, not the same-field Gram. This is a deterministic local variance kernel; exterior-weighted six norm readings and their physical relative covariance have not been evaluated.

Replay: check_ward_native_paired_disk_gram.mjs passes 6,561 nested even moments against exact four-coordinate sphere moments, 3,549 affine binomial identities, and 325 radial-tail recurrence identities. Odd terms vanish by reflection.
