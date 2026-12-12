# R162 — exact coefficient of the actual six-face Bianchi defect

D06 Issue #300 / evidence PR #303, original Wilson–Majorana; operator Renko6626; native Dot root analytics. Branch input d2e49e8c6dbec80f7f221f491d8baa79fd34e613, unchanged frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the actual narrow strict-negative inner strip, equal even all-AP torus, \(\beta=4\log N\), as in the independently audited companion bianchi_raw_curl161_prelim.md (immutable draft blob 15482a393b2ca18d1d523ead66fcf19e6a856640). Exact geometry and limiting Maxwell input are from that note; R94 fixed-cluster moment proof 690f98573a880ecdf6849b63c49adbe3049f7804 and R95 actual_quantitative_maxwell.md 501831e0ab5fa1987532bb0e93731e3199a712a7. No Codex, no signed conditional law, no change to the route, score, or milestone.

**Result.** For the identical six decoded principal logs in the original positive \(\mu_c\), with the companion's oriented order and fixed \(T(u)=-i u\cdot\sigma/2\) Lie norm, the scaled mean-square linear Bianchi defect has limiting constant
\[
 c_{\rm cube}=\frac92(2+x)^2+\frac98(2-x)^2>\frac{37013}{1458},
 \qquad x=4\int_{[-\pi,\pi]^4}\frac{u_i+u_j}{\sum_\ell u_\ell}\cos k_k\,\frac{d^4 k}{(2\pi)^4},
 \quad u_\ell=2-2\cos k_\ell.
\]
Here \(i,j,k\) are distinct axes tangent/tangent/normal to one pair of opposite cube faces, and \(x\in(16/81,2)\). This strengthens the companion's simple \(1/4608\) certificate and gives a one-scalar exact formula, with no numerical quadrature or assumption of independent faces. The same limit holds for the original normalized signed *bounded reading*. The resulting sharp-precision exclusion is about raw log coordinates, not D06's angular covariance or a source-weighted comparator.

## 1. Covariance of one color on the ordered actual cube

Index the six faces in the companion's ordered product, with the exact resulting outward signs. The opposite index pairs are \((1,4),(2,5),(3,6)\). The Gaussian limiting law has three independent colors with one-color covariance \(G\), the restriction of \(4\Pi_{\rm ex}\), and satisfies \(\sum_i F_i=0\) exactly. In the physical coordinate 3-plane, signed permutations followed by a translation of the unit cube into itself act transitively on faces, ordered opposite pairs, and ordered adjacent pairs. Under a reflection of that 3-plane the outward oriented two-forms acquire one common determinant sign, so the two-point matrix is preserved. Thus the diagonal value is a common \(g\), opposite faces a common \(o\), and distinct nonopposite faces a common \(d\). Exact closure gives \(g+o+4d=0\).

For each nonzero fine Fourier frequency the exact two-form projection in four dimensions is onto \(z\wedge\mathbf C^4\), \(z_\ell=e^{ik_\ell}-1\) and rank 3. By axis-permutation invariance its spatial diagonal entries have the same integral for all six oriented stored face types, so \(g=4(3/6)=2\). For two parallel faces, the diagonal Fourier symbol is \((|z_i|^2+|z_j|^2)/\sum_\ell |z_\ell|^2\), as follows by \(d(z)d(z)^*/|z|^2\) on two-forms. The opposite faces have opposite outward orientations and a translation by one normal-axis link, so \(o=-x\). The two real Fourier phases give cosine since the diagonal multiplier is even in the normal component. No phases from different orientations are discarded; the adjacent entry is determined by closure and symmetry instead. The bounded symbol is integrable, with value at the zero mode immaterial.

On the three-dimensional space \(A\) antisymmetric inside opposite pairs, \(G\) is multiplication by \(g-o=2+x\). On the two-dimensional space \(B\) symmetric inside opposite pairs and with total sum zero it is \(g+o-2d=(3/2)(2-x)\). It vanishes on constants. The full support on the closed subspace from the companion implies \(x<2\).

## 2. Ordered commutator norm with the actual opposite pairs

Write \(S\) for the \(6\times6\) skew matrix \(S_{rs}=\operatorname{sgn}(s-r)\); for one component of the BCH quadratic \(Q=\tfrac12\sum_{r<s}F_r\times F_s\), \(Q^3=\tfrac12 X^{\mathsf T} S Y\) with the independent Gaussian color columns \(X,Y\), each covariance \(G\). All three components have the same expectation of squares; Wick factorizes between distinct colors, so
\[
 {\mathbb E}\|Q\|^2=\frac34\|G^{1/2} S G^{1/2}\|_{\rm HS}^2.
\]
This formula counts each ordered pair once and uses the prescribed \(SU(2)\) bracket signs; it is not valid with an independently permuted BCH order.

Use orthonormal opposite-pair difference and sum bases \((e_i-e_{i+3})/\sqrt 2\), \((e_i+e_{i+3})/\sqrt 2\), \(i=1,2,3\). Since \(S_{i,j+3}=1\), \(S_{i+3,j}=-1\), and \(S_{i+3,j+3}=S_{ij}\) for \(i,j\le3\), the two same-parity blocks are both the \(3\times3\) skew sign matrix \(T\), while the difference-to-sum block is the all-ones matrix. The latter disappears on the sum basis's zero-total subspace \(B\) and there is no mixed \(A,B\) contribution. We have \(\|T\|_{\rm HS}^2=6\); with \(e=(1,1,1)/\sqrt3\), \(\|Te\|^2=8/3\). Therefore the compression to \(e^\perp\) has squared norm \(6-2(8/3)=2/3\), since the constant-to-constant entry is zero by antisymmetry. It follows that
\[
 \frac34\|G^{1/2} S G^{1/2}\|_{\rm HS}^2
 =\frac34\left[6(2+x)^2+\frac23\big(\tfrac32(2-x)\big)^2\right].
\]
The companion's BCH and moment limit identify this finite Gaussian coefficient with the **actual** limiting normalized squared sum; the negative sign of the BCH correction cancels in the squared norm.

## 3. Exact rational lower bound without integrating a lattice Green function

Let \(M=u_i+u_j\), \(U=u_i+u_j+u_m\) with \(m\) the fourth axis, and \(A_0=U+2\). Condition a uniformly integrated \(k\) on its other three coordinates, and write \(z=\cos k_k\). Since \(z\) is symmetric about zero, the conditional expectation of \(z/(A_0-2z)\) equals that of \(2z^2/(A_0^2-4z^2)\), which is strictly greater than \(1/A_0^2\) for \(U>0\); here \({\mathbb E}_k z^2=1/2\). The null set \(U=0\) does not enter. Hence \(x>4\mathbb E[M/A_0^2]\), the expectation now over the three independent cosines. Their \(u_\ell\) have mean 2 and second moment 6, so \(\mathbb E M=4\) and \(\mathbb E[M A_0]=36\) (the \(M^2\), \(M u_m\) and \(2M\) contributions are 20,8,8). Jensen for \(y\mapsto y^{-2}\) under probability tilted by \(M/\mathbb E M\) gives \(\mathbb E[M/A_0^2]\ge 4/9^2\). Thus \(x>16/81\). Expanding the formula shows \(c_{\rm cube}=\tfrac{45}{2}+\tfrac{27}{2}x+\tfrac{45}{8}x^2\) increasing on \(x\ge0\), giving the stated rational bound. No numerical approximation to the Green function is needed.

The exact orthogonal closure decomposition gives a lower constant \(c_{\rm cube}/6>37013/8748\) for \(\liminf \beta^2\mathbb E\sum_i\|X_i-Y_i\|^2\) in any coupling of raw logs \(X_i\) to closed \(Y_i\) in the positive law. The centered array \(Y_i=X_i-(\sum_j X_j)/6\) achieves equality among all closed arrays, without being Gaussian or furnishing a global compatible chart. Comparing the actual neutral angular response through an energy-weighted map can ignore or compensate this local component; no bound on that remaining term is inferred.
