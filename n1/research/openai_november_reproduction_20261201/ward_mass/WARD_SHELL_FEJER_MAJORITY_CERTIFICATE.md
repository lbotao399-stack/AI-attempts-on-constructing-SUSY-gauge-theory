# Lower-degree paired-transfer threshold brackets

Use the same commuting paired transfer contraction \(X_a\) and the same two original source amplitudes as in [the Bernstein certificate](WARD_SHELL_BERNSTEIN_CERTIFICATE.md). For \(0<d<1/2\), an ordinary scalar test polynomial can improve the degree from order \(d^{-2}\log(1/\epsilon)\) to order \(d^{-1}\log(1/\epsilon)\) at transition width \(d\).

Let \(\theta=\arccos(2x-1)\) and \(\theta_c=\arccos(2c-1)\). Convolve the periodic even step \(\mathbf1_{\{\cos\theta\ge 2c-1\}}\) with the Fejér kernel \(F_M(\phi)=M^{-1}(\sin(M\phi/2)/\sin(\phi/2))^2\), using measure \(d\phi/(2\pi)\). The result is the scalar polynomial
\[
q_c(x)=\theta_c/\pi+(2/\pi)\sum_{j=1}^{M-1}(1-j/M)\frac{\sin(j\theta_c)}{j}T_j(2x-1).
\]
The normalized kernel is positive, so \(0\le q_c\le1\). The mass at circle distances at least \(d\) is at most \(\pi/(Md)\), by \(|\sin(\phi/2)|\ge|\phi|/\pi\) for \(|\phi|\le\pi\). If \(|x-c|\ge d/2\), the angular distance from the opposite side of the step is at least \(d\), since cosine is 1-Lipschitz for circle distance. With \(M=\lceil16/d\rceil\), this bounds \(q_c\) by \(1/4\) on the lower side and by \(3/4\) from below on the upper side.

For odd \(n\) let \(B_n(z)=\Pr(\mathrm{Bin}(n,z)>n/2)\) and \(\epsilon_n=B_n(1/4)\le e^{-n/8}\). Literal binomial majority is monotone and \(B_n(1-z)=1-B_n(z)\). Set
\[
\ell_d=B_n(q_{1/2+d/2})-\epsilon_n,\qquad
u_d=B_n(q_{1/2-d/2})+\epsilon_n .
\]
Then \(\ell_d\le\mathbf1_{[1/2,1]}\le u_d\) on the whole interval, including \(x=1/2\). At \(x\ge1/2+d\), \(\ell_d\ge1-2\epsilon_n\); at \(x\le1/2-d\), \(u_d\le2\epsilon_n\). This follows by applying the opposite-side bounds on the shifted steps at the central threshold and at the two outer endpoints. Both polynomials have degree at most \(n(M-1)\). Use \(\ell_d(X_{a_2})\) with the original positive-source term and \(u_d(X_{a_1})\) with the original coherent reverse at the lower threshold endpoint. This uses only nonnegative powers of the two normalized transfers; the scalar coefficients can have either sign.

For a rational implementation, enclose each displayed Chebyshev coefficient and round with total absolute error at most rational \(\zeta>0\). The rounded polynomial \(\widetilde q\) has sup-norm error at most \(\zeta\). The rational polynomial \(q'=(\widetilde q+\zeta)/(1+2\zeta)\) lies in \([0,1]\) and differs from \(q_c\) by at most \(2\zeta\). Coupling \(n\) independent Bernoulli trials at inputs \(q',q_c\) bounds the majority-probability error by \(2n\zeta\). Subtract \(2n\zeta\) from the rounded lower bracket and add it to the upper bracket. This requires only certified primitive coefficients, without expanding the majority polynomial in a monomial basis for the rounding analysis. If evaluation uses raw transfer moments, cancellations among signed coefficients still require certified arithmetic and precise input moments. The analytic inequalities were also replayed on 8,020 scalar grid cases; that replay uses floating point and is not the certificate.

No native paired-transfer trace evaluation or endpoint sign is supplied.
