# Exact native conditional extraction on a one-link circle

Use the original AP Wilson–Majorana polynomial rows, with source coefficients extracted from the ordered Grassmann polynomial before normalizing. Fix the exterior links, and condition on the left-quotient coordinate for a selected link so \(U_{\ell}(\theta)=\exp(i\theta\sigma_a)V\). Haar disintegration gives uniform \(d\theta/(2\pi)\) in the fiber. The six incident plaquettes give a Wilson weight proportional to \(e^{A\cos\theta+B\sin\theta}\) with \(\rho=\sqrt{A^2+B^2}\le6\beta\).

For vacuum and the two-row cofactor terms considered here, the variable link enters through bilinears on its two 12-component Majorana endpoints. At most twelve such entries can appear in a Pfaffian monomial of the ordered Grassmann expansion, with Fourier degree at most two apiece through the adjoint action. Two fundamental clover marks add at most two further powers in total: any plaquette in a clover contains the chosen link at most once. Thus use a conservative Fourier degree \(d=26\). Bare-mass derivatives of these rows do not enlarge it. This degree statement concerns the indicated undivided single-history rows, not products of two rows in the same history or arbitrary higher source insertions.

Recover \(\widehat f_k\) for \(-26\le k\le26\) by the exact discrete Fourier transform at the 53 equally spaced angles. If \(A=\rho\cos\phi,\ B=\rho\sin\phi\), the normalized Haar fiber integral before the common outside factor is
\[
 \int e^{A\cos\theta+B\sin\theta} f(\theta)\frac{d\theta}{2\pi}
 =\sum_{k=-26}^{26}\widehat f_k I_{|k|}(\rho)e^{ik\phi}.
\]
Here \(I_k\) is the modified Bessel function; at \(\rho=0\) only \(k=0\) contributes. Certified Taylor bounds for the exponential can replace Bessel evaluation. This uses Pfaffian coefficients, not inverses, and works at Pfaffian zeros. Algebraic exterior inputs allow exact evaluation of the interpolation coefficients at cyclotomic points; general input requires enclosures.

For a source-targeted proposal \(h=\sum_i a_i |f_i|+\varepsilon\), pair the integrated signed row with the actual integrated denominator. At algebraic inputs the substitution \(s=\tan(\theta/2)\) turns each real \(f_i\), after multiplication by \((1+s^2)^{26}\), into a polynomial of degree at most 52. Split the circle at the real roots (including the point at infinity as needed), and integrate with the sign on each interval and certified incomplete moments. Identically zero terms are dropped. A floor \(\varepsilon>0\) provides a denominator floor; it is not a substitute for the original signed physical normalizer.

This is a finite conditional reduction at \(N=36\), not the full Haar average. With \(12N^4=20{,}155{,}392\) skew rows, brute-force dense Pfaffian evaluation at each interpolation node is prohibitive. The reduction itself proves neither mixing nor a lower bound on the complete signed signal. Rank-local updates at nonsingular reference nodes may reduce cost, but need separate treatment across zeros.
