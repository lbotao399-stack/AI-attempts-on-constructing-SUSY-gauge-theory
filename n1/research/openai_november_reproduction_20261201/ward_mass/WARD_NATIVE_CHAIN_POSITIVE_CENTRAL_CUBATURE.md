# Positive scalar cubature for the coupled native 4–5–6 Wilson chain

Fix the straight-bond \(N=36,\ m=-1/2,\ \beta=4\log36\) physical chart of the exact native leaf proof, holding the two original source marks fixed. Both temporal plaquettes stay active. For \(s=y_0\), \(y=(s,\sqrt{1-s^2}n)\), \(n\in S^2\), the true spectator leaf fields coincide, \(a_\pm(y)=\beta(5e_0+y)\), with \(t(s)=|a_\pm|^2=\beta^2(26+10s)\). Conditional leaf independence holds only given this actual middle quaternion and the fixed exterior. Let \(F\) be an original, undivided raw row; it retains the full sea and contacts, and has degree at most four in each spectator as verified in the same-bond chart.

## One positive scalar rule for all the raw rows

Put \(D_k(t)=Z^{(k)}(t)\). The exact tensor leaf identity gives the unnormalized two-leaf average
\[
N(s,n)=\sum_{k,l=0}^4Q_{kl}(y)D_k(t(s))D_l(t(s)),\qquad \deg Q_{kl}\le12.
\]
Angular averaging annihilates odd transverse powers, and sends each monomial with \(b,c,d\) all even to
\[
y_0^ay_1^by_2^cy_3^d\ \longmapsto\
s^a(1-s^2)^{(b+c+d)/2}\int_{S^2}n_1^bn_2^cn_3^d\,d\sigma .
\]
The resulting coefficients \(H_{kl}(s)\) are polynomials of degree at most 12. A positive angular rule, if using native values instead of polynomial tensors, uses seven Gauss-Legendre axial nodes and thirteen equispaced azimuths. The azimuths kill every nonzero frequency of absolute value at most twelve; the surviving azimuthal constant is a polynomial of degree at most twelve in the axial coordinate. The scalar collapse uses aligned physical staples; the antecedent leaf identities hold for arbitrary staples.

Let \(D_{k,M}\) be terms \(0,\dots,M\) in the positive radial derivative series. Use the Gaussian rule \((s_i,w_i)\) with \(M+7\) nodes for
\[
d\nu(s)=e^{4\beta s}\frac2\pi\sqrt{1-s^2}\,ds .
\]
Both truncated angularly averaged numerator and truncated vacuum \(D_{0,M}^2\) have degree at most \(2M+12\), so this same positive Gaussian rule integrates them exactly. For implementation the scalar moments of the base measure follow by repeated differentiation, \(\partial_\lambda^bZ(\lambda^2)|_{\lambda=4\beta}\), including pairings, or directly by the positive exponential series against exact even Haar moments. Enclose Gaussian nodes by the symmetric Jacobi matrix and weights by Christoffel sums, or directly integrate the coefficient-contracted polynomial against scalar moments. No enclosure of these Gaussian nodes is claimed here.

## Relative truncation bound before signed cancellations

At a Gaussian node the actual untruncated leaf contractions can be used, weighted by the correct \(D_0(t(s_i))^2\). Let \(\varepsilon=\sup_{k\le4,\ 0\le t\le8100}(D_k/D_{k,M}-1)\), where \(8100\) is valid from \(\beta<15\). The ratio of \(D_k\)'s coefficients to those of \(D_0\) decreases with order \(n\). Thus the omitted/included ratio is bounded by \(k=0\). For that series it is increasing in \(t\): compare each tail power \(i>M\) with each partial-sum power \(j\le M\) after cross multiplication. At \(t=8100\), bound the tail by its first term divided by \(1-2025/((M+2)(M+3))\). Exact integer inequalities give \(\varepsilon<10^{-15},10^{-20},10^{-26},10^{-32}\) at \(M=88,96,104,112\), respectively.

Write \(C\) for the sum of absolute coefficients of the original raw spectator polynomial \(F\), before contraction. For a leaf monomial expand the labeled-pair derivative formula. The sum of absolute terms equals the same monomial moment evaluated in the **coordinatewise absolute** leaf field: all Kronecker factors and radial derivatives are nonnegative. That field has the same norm, and the monomial has modulus at most one on \(S^3\). Hence the sum is bounded by \(D_0(t)\). Apply this to both leaf factors. Replacing \(D_kD_l\) by its cutoff changes each paired term by at most a fraction \(1-(1+\varepsilon)^{-2}\) of its full magnitude. Therefore at every \((s,n)\), with \(\eta=(1+\varepsilon)^2-1\), the numerator error is bounded by \(\eta C D_0(t)^2\). This avoids an exponential absolute radial-error loss or an assumed nonzero raw row. The vacuum error is nonnegative and bounded by the same relative fraction.

Let \(N,B\) be the continuous full numerator and pure-Wilson vacuum integral, and \(N_g,B_g\) the finite Gaussian sums using the full (untruncated) leaf contractions. The truncated continuous and Gaussian answers coincide. It follows that \(B_g/B\in[(1+\eta)^{-1},1+\eta]\), \(|N-N_g|\le\eta C(B+B_g)\), and \(|N_g|\le C B_g\). Consequently
\[
\left|\frac{N}{B}-\frac{N_g}{B_g}\right|\le(3+\eta)\eta C .
\]
In particular \(M=104\) needs 111 positive scalar nodes and gives error below \(7\cdot10^{-26} C\) before interval evaluation of those nodes and the physical native rows. For the original even polynomial, the 600-cell product reconstruction gives a loose fallback \(C\le1475^3\max_{\rm nodes}|F|\): the coefficient \(\ell^1\) norm of \(K(x\cdot q)\) is at most \(3+48\left(\sum |q_i|\right)^2+80\left(\sum |q_i|\right)^4\le1475\). Prefer actual coefficient bounds. Errors in readouts at quadrature nodes propagate with positive weights, not signed interpolation weights.

The polynomial envelopes for \(A=\sum_j\lambda_j|F_j|\) or covariance can be integrated by this same scalar collapse with angular precision and scalar node count adjusted to the actual increased degree. A physical signed mean divides by the separately enclosed \(A\) integral, not the pure-Wilson vacuum. No same-history quadratic is substituted for products of independent integrated raw rows.

## Exterior-stable extension: small transverse staple mismatch

The same positive normalized scheme also covers an open set of genuinely unaligned exteriors. Rotate only the center coordinates so its *actual* tilt \(h_0\) is axial (choose any axis if \(h_0=0\)); transport the raw \(Q_{kl}\) under the same rotation. Write the two exact leaf arguments \(t_{\pm,0}(s)+u_\pm(y)\), where \(t_{\pm,0}=c_\pm+d_{\pm,0}s\) and the \(u_\pm\) are the transverse linear parts. The actual base and full arguments are nonnegative, and their bounds are both \((|h_\pm|+|J_\pm|)^2\le8100\) for the true clocks 4–5–6 geometry, since the leaves have at most five staples of norm \(\beta\) and one shared plaquette. Set \(U=\max_{\pm}|d_{\pm,\perp}|\).

Expand \(D_k(t_{\pm,0}+u_\pm)\) to order \(J\) in \(u_\pm\), and truncate the remaining radial derivatives at order \(M\). Termwise comparison of the positive series gives
\[
\frac{D_{k+j}(v)}{D_k(v)}\le \frac{1}{4^j(k+2)_j},\qquad v\ge0.
\]
The \(j=1\) case bounds the logarithmic derivative by \(1/8\), so \(D_k(t_{\pm,0})/D_k(t_{\pm,0}+u_\pm)\le e^{U/8}\). Consequently the absolute derivative error divided by the full derivative is bounded by
\[
\vartheta(U,J,M)
\le e^{U/8}\sum_{j>J}\frac{(U/4)^j}{j!(j+1)!}+\varepsilon_M e^{U/4}.
\]
For the second term, the absolute sum of included Taylor terms is bounded by \(e^{U/8}D_k(t_{\pm,0})\); apply the same \(k=0\) relative radial tail, which bounds *all* derivative orders. No alignment is substituted into weights or coefficients before this estimate.
The truncated angular degree is now at most \(12+2J\), and the truncated polynomial degree at most \(2M+12+2J\), so use \(M+J+7\) positive Gaussian nodes against the actual central scalar tilt and increase the positive angular rule accordingly. The same argument with coordinatewise-absolute arguments for the leaf monomial factors gives a numerator and vacuum pointwise **absolute** error bounded by \(\eta C D_0(t_-)D_0(t_+)\), with \(\eta=2\vartheta+\vartheta^2\) (the vacuum has \(C=1\)). Without assuming either truncation sign, equality of truncated Gaussian and continuous integrals implies \(B_g/B\le(1+\eta)/(1-\eta)\) and \(|B-B_g|\le\eta(B+B_g)\); the normalized signed row error is at most \(4\eta C/(1-\eta)\). The exact non-polynomial integrands at nodes continue to use the actual two leaf Wilson tilts.

For example, all genuine exteriors with \(U\le1\) use \(J=12,M=104\): the Taylor tail is below \(10^{-28}\) and the combined \(\vartheta\) below \(2\cdot10^{-26}\) (coarse integer proof uses \(e^{1/8},e^{1/4}<3/2\) and geometric series). This gives 123 positive scalar nodes. Large transverse mismatches still admit the uncompressed general tensor identity; this quantitative low-order bound does not cover the entire exterior distribution.

## Explicit scalar nodes: avoid the moment-matrix conditioning entirely

For a replay that needs no high-order tilted Jacobi certification, replace the base measure by semicircle Haar and include the actual axial exponential in the integrand. Set \(H=|h_0|\le4\beta<60\). The common factor \(e^{-H}\) cancels; expand \(e^{H(s+1)}\) through degree \(L=260\). On \(0\le H(s+1)\le120\) its relative tail is \(<10^{-28}\): just as for the radial series the tail/partial ratio increases with its nonnegative argument, and at 120 the first omitted term and the geometric ratio \(120/(L+2)\) give the exact integer check reproduced in the verifier. With both leaves radially truncated, and including transverse Taylor cutoff \(J\) when needed, the entire scalar polynomial has degree at most \(D=2M+12+2J+L\).

The normalized semicircle Gaussian rule has the explicit positive nodes and weights
\[
s_i=\cos\frac{i\pi}{n+1},\qquad w_i=\frac{2}{n+1}\sin^2\frac{i\pi}{n+1},\quad 1\le i\le n,\qquad n=\left\lceil\frac{D+1}{2}\right\rceil.
\]
To verify exactness, put \(s=\cos\theta\). Chebyshev polynomials of the second kind have \(U_j(s)=\sin((j+1)\theta)/\sin\theta\), and the required moment of \(U_j\) is zero for \(1\le j\le 2n-1\). The nodal weighted sum is the same first discrete sine-orthogonality row; frequencies \(n+1\) vanish and \(n+2,\ldots,2n\) fold to \(n,\ldots,2\) with a minus sign. Verification includes 1278 exact modular scalar quadrature identities across six sizes after expanding monomials (see verifier). In the aligned physical chart \(M=104,J=0\) gives 241 explicitly known nodes, and for \(U\le1,M=104,J=12\) it gives 253. Evaluate the **full** exponential and full leaf moments on those nodes. For the pointwise error estimate replace \(\eta\) by \(\eta+\varepsilon_{\exp}(1+\eta)\), since the approximate pair magnitude is bounded by \(1+\eta\) times the original absolute pair bound. The exactness/equality argument and positive-weight normalizations then apply unchanged.

## Scope

This provides a finite positive cubature with rigorous signed-row truncation error for the true coupled path with fixed marks. The modular replay compares rotational scalar collapse with direct \(S^3\) moments and verifies exact rational tails. It supplies no newly evaluated complete native row, absolute-law sign, unrestricted Haar sign, or score increase.
