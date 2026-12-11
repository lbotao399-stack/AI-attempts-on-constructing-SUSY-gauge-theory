# Positive-mass Pfaffian comparison for a local gauge surgery

An endpoint comparison in the actual overlap law; it does not assert any nontrivial surgery has positive native frequency. Consider two gauge fields \(U,U'\) on the same lattice and boundary conditions differing on \(r\) links, with Wilson kernels \(H,H'\) both bounded and uniformly gapped. No gap along an interpolating field is assumed. Let \(S\) be the endpoint sites of the changed links, and \(P_L\) the site projection onto distance \(\le L\) from \(S\), including spin and color.

The resolvent-difference identity in the sign representation gives
\[
 \operatorname{sign}H'-\operatorname{sign}H
 =-\frac1\pi\int_{\mathbb R}(H'-it)^{-1}(H'-H)(H-it)^{-1}\,dt .
\]
Here the integral of the *difference* converges in operator norm. For \(g\) a common Wilson gap, the spectral denominators are \(\sqrt{g^2+t^2}\). A Combes–Thomas conjugation by \(e^{a d(\cdot,S)}\) with \(a>0\) fixed small perturbs either finite-range \(H\) by at most \(g/2\), uniformly in volume. The weighted resolvents therefore have norm at most \(2/\sqrt{g^2+t^2}\). Since \(H'-H=P_S(H'-H)P_S\), sandwiching by a weight on just the left or just the right proves
\[
  \|D'-D-P_L(D'-D)P_L\|\le Ce^{-aL},
  \qquad \operatorname{rank}P_L\le Cr(1+L)^4 .
\]
The local difference norm is bounded independently of \(r\), since both Wilson kernels have uniformly bounded norms. This proves the volume-uniform singular-value decay
\[
  s_j(D'-D)\le C\exp[-c(j/r)^{1/4}]
\]
after enlarging the prefactor for early singular values.

For physical mass \(D_m=mI+(1-m)D\), \(0<m\le1\), the actual singular floor is \(m\). The determinant inequality \(|\det(I+A)|\le\prod_j(1+s_j(A))\), applied to \(D_m'D_m^{-1}\) and its reverse, and the exact square-root relation of determinant to Majorana Pfaffian modulus yield
\[
 \left|\log\frac{|\operatorname{Pf}(CD_m')|}{|\operatorname{Pf}(CD_m)|}\right|
 \le \frac12\sum_j\log(1+s_j(D'-D)/m)
 \le Cr(1+\log(1/m))^5 .
\]
For the last bound use blocks \(j\sim r k^4\) and the split \(k\lesssim 1+\log(1/m)\) versus the exponentially decaying tail. There is no \(1/m\) loss and no total volume factor for a bounded-link edit. The estimate is independent of topology along the interpolation, and includes fully saturated exact zero sectors at positive mass.

For the original local Wilson weight an \(r\)-link change costs at most \(C\beta r\) in log weight. A collar ratio must be supplied separately, for instance by a positive uniform margin on every modified plaquette at both endpoints. A native lower probability still needs measure distortion or a common conditional Haar patch and a starting event. In particular this statement does not construct a compact-support transition between different strict-admissibility sectors, and it is not a substitute for a bound on the massless Pfaffian or a tilted source expectation. It is applicable to original-law positive-mass endpoint/ingress comparisons wherever the local surgery and collar hypotheses are met.
