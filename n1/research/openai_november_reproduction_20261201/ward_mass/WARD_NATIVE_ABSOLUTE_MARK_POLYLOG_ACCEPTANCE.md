# Polylogarithmic worst-case absolute-mark acceptance for fixed native Wilson blocks

Consider \(k\) actual active \(SU(2)\) links, with \(k\) fixed, conditioned on any frozen exterior. In the true conditional Wilson exponent \(\Phi=\beta\sum_{\Box}\operatorname{ReTr}(U_\Box)/2\), keep every plaquette meeting the block exactly once. Let \(p_j\) be the real *raw* complete marked Pfaffian/cofactor polynomials on the block, of degree at most \(d_i\) in quaternion \(i\), where the degrees do not depend on \(N\). The positive mark is \(A=\sum_j\lambda_j|p_j|\) with the original positive weights, and is assumed not identically zero on this conditional. Write \(a_A=\mathbb E_W A\) for the exact coupled Wilson conditional expectation.

There is an explicit coefficient envelope \(M\ge A\) with
\[
 \frac{a_A}{M}\ \ge\ C_{k,\mathbf d}(1+\beta)^{-3k/2-\sum_i d_i}.
 \tag{1}
\]
The constant is independent of the exterior, the scale/sign of the physical rows, and \(N\). Combined with an exact coupled-Wilson pair sampler of exterior-uniform efficiency, this gives a worst-case expected number of pivot candidates polynomial in \(\log N\) at \(\beta=4\log N\) before a true absolute-marked block draw. Neither evaluation time per Pfaffian sample nor global mixing follows from (1). The exponent and constant are worst-case, not a prediction of practical acceptance.

## Envelope and local observation of every fixed-degree row

Rotate each quaternion by an orthogonal frame and use \(q(y)=(1-|y|^2,2y)/(1+|y|^2)\) on each copy of \(S^3\). For any of these frames \(Q_j(y)=p_j(q(y_1),\ldots,q(y_k))\prod_i(1+|y_i|^2)^{d_i}\) is a polynomial with total degree \(\le2d_i\) in each coordinate triple \(y_i\). Every monomial of degree \(\ell_i\le2d_i\) in \(y_i\), divided by \((1+|y_i|^2)^{d_i}\), has magnitude \(\le1\), also at the omitted point by continuity. Thus \(M=\sum_j\lambda_j\sum_\alpha |[y^\alpha]Q_j|\), taken in any fixed chart, is an envelope. Finite-dimensional norm equivalence gives \(M\le C_{\mathbf d}\sup A\): apply coefficient \(\ell^1\) versus \(L^1\) on the unit cube to each \(Q_j\) and use the bound \((1+|y_i|^2)^{d_i}\le4^{d_i}\) there. Sum the local integrals before bounding by the supremum of \(A\), so the constant need not count rows. One constructive norm equivalence expands in product Legendre polynomials; the coefficient of each product is bounded by its inverse squared norm times the \(L^1\) norm (the product has supremum at most one), and their monomial coefficient sums are finite and explicit.

More precisely, with a chart around *any* point and \(0<r\le1\), coefficients of \(Q_j(rz)\) give \(\sup |p_j|\le r^{-2\sum_i d_i}\|Q_j(r\,\cdot)\|_{\rm coeff}\). Thus for \(Q_r=\{y: |y_{i,b}|\le r\}\),
\[
 \int_{Q_r} A(q(y))\,dy
 \ \ge\ C_{k,\mathbf d}\,r^{3k+2\sum_i d_i}\ \sup A .
 \tag{2}
\]
Sum the rowwise \(L^1\) inequalities with their positive weights, using \(\sum_j\lambda_j\sup|p_j|\ge\sup A\); do not cancel marked signs. This works even when all rows vanish at the Wilson maximum.

## Uniform Wilson cap and proof of (1)

Choose the chart centers at a global maximum \(x_*\) of \(\Phi\) on the compact product manifold; this is only a proof device. The sampling algorithm does not need that maximum, and \(M\) can be formed in a fixed standard chart. The gradient in each angular direction vanishes at \(x_*\). Along product geodesics from \(x_*\), each differentiated active quaternion (or inverse) contributes at most its angular speed; each second derivative of a plaquette term has magnitude at most the sum of active speeds in that plaquette squared. Each active link occurs in at most six plaquettes, so the summed bound is \(C_k\beta\) times squared distance. The stereographic cap with \(r=(1+\beta)^{-1/2}\) has distance \(O_k(r)\), hence \(\Phi\ge\Phi(x_*)-C'_k\). Haar has a density bounded below on this coordinate cube, uniformly in the chosen centers. Finally \(Z_W=\int e^\Phi d{\rm Haar}\le e^{\Phi(x_*)}\) for normalized product Haar. Combine these facts with (2) to obtain \(a_A\ge C r^{3k+2\sum d_i}\sup A\); compare \(M\) to \(\sup A\). Zero polynomials and redundant quaternion coordinate representatives cause no difficulty because the certificate uses the reduced stereographic numerator of the *function on the group*, not arbitrary bare quaternion coefficients.

For fixed \(k\), the original link changes enter the native Majorana matrix through bounded-dimensional endpoint blocks and adjoint primitives quadratic in a link quaternion. A Pfaffian minor expansion uses at most a fixed number of varied entries per link; the fixed marked-source polynomial insertions contribute bounded additional link degree. This is a degree count of the original complete raw numerator, not an inverse/Pfaffian rational truncation. Choose \(d_i\) from that actual count (larger certified degrees are allowed); do not apply the result to quotients with variable denominators masquerading as raw rows.

This bound addresses a local rejection construction on arbitrary frozen exteriors. It does not sample the exterior, bound the number of sweeps in a full lattice, or settle the signed Ward target.

The companion checker passed 8,383 exact integer checks of stereographic numerator evaluation, the coefficient envelope, radial scaling, and reduction of the sphere-relation polynomial to zero. In a physical implementation the finite polynomial can be reconstructed by exact or directed tensor interpolation; at fixed degrees the number of interpolation evaluations does not grow with \(N\). If using directed coefficient intervals, refine until total widths are at most a certified positive lower bound on the weighted coefficient \(\ell^1\) norm. The nonzero-mark hypothesis guarantees termination, and the outward envelope then increases \(M\) by at most a fixed factor. This does not bound the arithmetic precision needed for a particular exterior or the cost of one original cofactor evaluation.
