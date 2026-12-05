# B08.5: stable one-sided reconstruction of the uncut native mark

Start from the existing exact raw physical polynomial
\[
 F(\alpha)=\partial_z\operatorname{Pf}(C[D+\alpha P+zB])|_{z=0},
 \qquad \deg F\le d=\operatorname{rank}(P)/2 ,
\]
with the literal ordered fine marks, original AP clock, normalized source \(B\) of norm at most one, and all physical Gaussian factors/contacts restored as specified in the underlying uncut reconstruction. Everything below is pointwise cofactor algebra before taking the actual gauge integral; there is no assumption that an individual width preserves the sign.

The uniform-grid identity has coefficient total variation \(2^{d+1}-1\). Instead let \(a>0\) be exactly the native positive width, \(b=a/2\), and for \(d\ge1\) set \(h=b/(4d^2)\). Evaluate at the positive widths
\[
 \alpha_j=(b+h)/2+(b-h)\cos(j\pi/d)/2,\qquad j=0,\ldots,d .
\]
These are all in \([h,b]\), and thus below native width. If \(t_0=-(b+h)/(b-h)<-1\), let \(c_j\) be the Lagrange weights at \(t_0\) for the Lobatto nodes \(t_j=\cos(j\pi/d)\). Then \(F(0)=\sum_j c_jF(\alpha_j)\) exactly, with
\[
  \sum_j|c_j|=|T_d(t_0)|\le \cosh(2/\sqrt3)<2 .
\]
Indeed \(c_j\) has sign \((-1)^{d+j}\) because the nodes are decreasing and \(t_0\) lies to their left. The alternation \(T_d(t_j)=(-1)^j\) makes the sum of absolute values equal the extrapolated Chebyshev polynomial up to its common sign. Also \(|t_0|-1=2/(4d^2-1)\le 2/(3d^2)\); use \(\operatorname{arcosh}(1+x)\le\sqrt{2x}\). For \(d=0\), one value at \(b\) suffices with total variation one. The estimate is independent of retained rank although the number of evaluations is \(d+1\). These are exact algebraic nodes; numerical differencing is not being justified by the bound on evaluation weights alone.

For each node use complex Cauchy radius **\(b=a/2\), not the smallest real width**. Let \(Q_B\) contain the normalized literal source support, with its native charge closure and rank \(q_B\), and \(Q'\) contain \(P,Q_B\). The rank-\(q_B\) determinant bound from the previous note applies at any positive radius, so
\[
 |F(\alpha_j)|\le 2^{q_B/4} b^{-1}p(D+\alpha_jP+bQ_B)
             \le 2^{q_B/4} b^{-1}p(D+aQ').
\]
The final ordering holds because \(\alpha_j+b\le a\) and both projections lie below \(Q'\). Thus the physical uncut signed coefficient has a common true positive reference at **exactly** native width on the enlarged source support:
\[
 \left|\frac{F(0)}{p(D+aQ')}\right|\le
 \frac{4\,2^{q_B/4}}{a}
\]
where the ratio is defined as zero on the reference-zero set, on which the raw coefficient is proven zero by the same bound. This costs neither exponential interpolation conditioning in \(\operatorname{rank}P\), nor a Cauchy factor \(d^2/a\), and still includes the raw null-pair insertions. The original literal source amplitude multiplies the right-hand side; an actual contact proportional to the unperturbed Pf has the same positive reference without a derivative cost. The exact reference/original partition ratio is still required for any normalized ambient assertion. This is a better representation of the original signed mark, not a lower bound, and it does not close the local renormalized soft-mass gate.
