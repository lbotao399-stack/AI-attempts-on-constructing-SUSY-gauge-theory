# Target precision for an outward N36 radial replay

Use the [rank-16 compressed two-link update](WARD_N36_JOINT_RADIAL_RANK_CUBATURE.md) and the 34-row two-pin skew matrix \(S\) at each node. For the local pair used there the pin sites and the active endpoint sites are disjoint, so the combined embedding of the spin pin and compressed update columns is isometric. The AP free inverse bound is \(2\) at the fixed mass: with \(t_\mu=1-\cos k_\mu\), \(W=\sum_\mu t_\mu\), the free squared singular value is \((W-\tfrac12)^2+\sum_\mu(2t_\mu-t_\mu^2)=\tfrac14+W+2\sum_{\mu<\nu}t_\mu t_\nu\); the reduced link block norm is at most \(2\). The update in the auxiliary sector is \(W+Q\) in the reduced skew representation, with the block structure controlled by the identity coupling and the selected Green block. In the conservative bound one may use \(\|S\|_2\le 5\) by triangle inequality rather than requiring a sharper \(\le3\) decomposition. Explicitly skew-fill the matrix, using one choice of upper inputs and exact negative transpose.

For a complex \(2n\times2n\) skew matrix of norm at most \(L\), and a skew perturbation of norm at most \(\delta\),
\[
 |\mathrm{Pf}(S+E)-\mathrm{Pf}(S)|\le n\delta(L+\delta)^{n-1}.
\]
In a unitary congruence bringing the matrix at a point on the segment to skew canonical form, the first derivative differentiates one of \(n\) blocks; each remaining factor is bounded by \(L+\delta\), and each derivative entry by \(\delta\). Integrate the derivative; degeneracies cause no problem because it is a polynomial identity. For \(n=17,L=5,\delta=10^{-38}\), the error per pin is below \(2.60\times10^{-26}\), and the local clover combination with at most eight terms of coefficient magnitude at most \(1/32\) has error below \(6.50\times 10^{-27}\) before coefficient enclosures. This is a sufficient **target** matrix accuracy, not an observed accuracy. With a verified sharper matrix norm one can relax it.

For the weights, the raw local mark is bounded by \(5^{17}/4<1.91\times10^{11}\) in this conservative budget, so total weight \(\ell^1\) error \(10^{-37}\) contributes less than \(1.91\times10^{-26}\). Enclose the quadrature nodes, the embedding/square roots, and the radial prefactors as well as the actual AP Green matrix. These bounds do not rely on repeated sums agreeing after severe cancellation and are narrow compared with the observed conditional \(10^{-21}\) scale. They do not establish an outward result until executed at all nodes, and do not address integration over the frozen exterior.

## Outward radial component executed

Let \(K=6\beta=24\log36=96[\operatorname{atanh}(1/5)+2\operatorname{atanh}(1/3)]\), \(H=2K\), and \(x=K(1-u)=H(1-a)\) where \(a=(1+u)/2\). The unnormalized radial beta-\((3/2,3/2)\) moments, up to a common factor, have the positive series
\[
 M_k=H^k\sum_{j\ge0}\frac{H^j(3/2)_j(3/2)_k}{j!(3)_{j+k}},\qquad m_k=M_k/M_0 .
\]
For \(j\ge701\) the ratio \(H(2j+3)/[2(j+1)(j+k+3)]<1/2\); after retaining \(0\) through \(700\), the tail is bounded by twice the first omitted term. Use the first 100 terms of \(\operatorname{atanh} v\) with tail bounded by \(v^{201}/(201(1-v^2))\). Directed integer interval arithmetic at scale \(10^{80}\) then obtains the monic degree-five Stieltjes polynomial in \(x\), brackets its five roots by sign bisection, transforms to \(u=1-x/K\), and integrates the five Lagrange weights in the moment intervals. Maximum interval lengths were about \(1.02\times10^{-50}\) for \(u\) and \(7.05\times10^{-48}\) for the weights; all weight intervals are strictly positive. Rounded display values, rather than interval endpoints, are:
\[
\begin{array}{r|r}
 u & w\\\hline
 .994999070308710135 & .417971819267925028\\
 .979600544572178001 & .465561389678499948\\
 .952421131352388602 & .110356583789846478\\
 .910203403550785379 & .006066441756346144\\
 .844012675702593081 & .000043765507382402
\end{array}
\]
The radial component alone now has more than the needed precision. The full 125-node signed cofactor interval, including angular roots, selected Green blocks, and correctly skew-filled matrix arithmetic, is not evaluated here.
