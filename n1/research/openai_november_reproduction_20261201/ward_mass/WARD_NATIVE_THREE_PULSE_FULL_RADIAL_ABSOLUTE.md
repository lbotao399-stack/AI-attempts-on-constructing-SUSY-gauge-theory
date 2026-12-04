# Full radial absolute-reference normalization on the native three-pulse exterior

This uses the actual heavy \(N=36,\ m=-1/2,\ \beta=4\log36\) three-pulse noncommuting frozen exterior of WARD_NATIVE_THREE_PULSE_ABSOLUTE_DESIGN. The complete variable link, including its radius and orientation, is integrated under its original normalized Wilson-only factor \(e^{H(q_0-1)}/Z(H)\), with \(H=6\beta\). All three frozen links stay in the genuine \(48\times48\) AP compressed cofactor solve; the original signed rows, ordering, and \(q_0\) clover factors are unchanged. Write \(u=q_0^2\), and set \(A=|p_{\rm vac}|+10^{13}\sum_{j=1}^6|p_j|\). The goal is the full **one-link** conditional absolute normalization \(a=\mathbb E_H A\) and the independent original signed contractions on the same exterior, not a signed full-volume measurement.

## Exact radial quadrature and certified polynomial control

At each \(u\) the conditional angular variable \(n\) is uniform on \(S^2\) and is integrated with the exact degree-20 product rule. The folded law of \(u\) is the original one with \(\cosh(H\sqrt u)\); no surrogate radial weight is introduced. With its first 12 directed normalized moments in \(u\), construct the monic orthogonal polynomial of order six using the Hankel system. Positive density on \((0,1)\) gives a positive definite moment matrix and interior simple roots. Isolate each root by an outward sign change and compute weights by integrating its cardinal polynomial; the rule is exact through degree 11. Verify each moment up to degree 11 and each positive weight with directed arithmetic. Combined with the 231-node angular product rule this evaluates all signed mean rows and their full squared moments in 1,386 physical native solves. Indeed each vacuum or separated-source angular square has degree at most 20 in the original quaternion, hence its angle average has degree at most 10 in \(u\). The center transformation \((q_0,n)\mapsto(-q_0,-n)\) preserves each original raw row; it is the reason the folded law applies to all the stated moments.

At fixed \(u\), define \(g_j(u)=3\langle n_1 p_j\rangle/[\sqrt u\sqrt{1-u}]\) for the six source rows, and \(v(u)=\langle p_{\rm vac}\rangle\), angle brackets for native \(S^2\) averaging. These are polynomials of degree at most four. For \(g_j\), the odd total transverse degree surviving projection onto \(n_1\) must be matched by odd \(q_0\) parity; after removing the two factors only powers of \(u\) and \(1-u\) remain. Use five distinct native radial points to reconstruct each polynomial and the sixth as an independent directed equality. Directed Bernstein coefficients certify each \(g_j\)'s constant sign on \([0,1]\) and \(v(u)>0\) on that same full interval. Neither positivity nor fitted signs are borrowed from the two earlier slices.

Use \(p_j^0=q_0\sqrt{1-u}\,n_1 g_j(u)\) on the positive hemisphere and extend by simultaneous center symmetry. The full L² projection error is exact from the same native squared moments:
\[
 e_j^2=E_H p_j^2 - E_H[u(1-u) g_j(u)^2]/3,\qquad
 e_v^2=E_H p_{\rm vac}^2-E_H v(u)^2.
\]
Thus \(A_0= v(u)+10^{13}\sum_j|p_j^0|\) differs from \(A\) in L² by at most \(E=e_v+10^{13}\sum e_j\). Averaging conditional angles converts \(|p_j^0|\) into \(\sqrt{u(1-u)}|g_j(u)|/2\). The remaining nonpolynomial radial factor is integrated exactly by folding to \(q_0=x\in[0,1]\):
\[
 E_H\!\left[\tfrac12 u^k\sqrt{u(1-u)}\right]
 =\frac{2e^{-H}}{\pi Z(H)}\int_0^1 x^{2k+1}(1-x^2)\cosh(Hx)\,dx.
\]
The even exponential series now has elementary rational polynomial moments and a proven positive uniform tail. Together with the Bernstein signs it yields directed \(\alpha=E_H A_0\), and \(a\in[\alpha-E,\alpha+E]\). This is a deterministic enclosure of the actual **absolute** conditional normalization, not just a quadrature on finitely many symmetry or radial slices.

## Verified finite result

The six Gauss nodes in \(u\) are approximately \(0.66932,0.78483,0.86719,0.92696,0.96799,0.99206\). These are integration nodes with verified positive moments, not samples from or replacement for the true finite radial law. The full-angle and radial integrated signed vacuum is about \(0.98016027700004\), and its pointwise angular mean over **all** \(u\in[0,1]\) exceeds \(0.76070\) by the Bernstein certificate. A floor for the true angular absolute mean then follows by the triangle inequality. The residual norm is \(E<1.26940\cdot10^{-7}\). The actual full conditional absolute normalization satisfies
\[
 1.41797476412<a<1.41797501801.
\]
The previous two radial slice values near 2.008 and 1.809 are not substituted for the true total. The full signed angle/radius mean still uses the Wilson-only normalization \(Z(H)>0\) and flat-sea units; contracting the complete independently averaged rows gives
\[
 P\in(-8.657848,-8.657847)10^{-52},
 \qquad \widehat\delta\in(9.002163,9.002164)10^{-52}.
\]
For the exact absolute-reference projected readout on this frozen exterior, divide the signed mean vector by \(a\) and both independent-history bilinears by \(a^2\). This changes neither sign and no pointwise sea is divided out. An ambient sampler must still assign its original Wilson and absolute weights to **the exteriors themselves**. These bounds cannot supply that exterior law or an unrestricted determinant margin. No scoring gate follows.
