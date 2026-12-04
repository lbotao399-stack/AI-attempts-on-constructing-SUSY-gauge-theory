# Weighted-orbit variance control for native Ward importance histories

Take each exact frozen exterior of a selected link, with the actual conditional Wilson multiplier \(W(q)>0\), native complete oriented rows \(F(q)\), and any positive envelope \(A(q)=\sum_i\lambda_i|F_i(q)|\) (include prescribed vacuum). Fix a Haar-preserving involution \(J\), chosen measurably from the exterior and not from independent-history samples, and use the *same* native law on both physical copies. Write
\[
 W_\circ(q)=(W(q)+W(Jq))/2,\quad
 \bar F(q)=\frac{W(q)F(q)+W(Jq)F(Jq)}{W(q)+W(Jq)},\quad
 \bar A(q)=\frac{W(q)A(q)+W(Jq)A(Jq)}{W(q)+W(Jq)} .
\]
The base orbit law has density \(W_\circ\) against the Haar orbit pushforward. Its reference density is \(W_\circ\bar A/Z_A\). A Ward one-history weighted row under the original link-space source reference is \(F/A\). Its conditional expectation at the orbit under that same reference is exactly \(\bar F/\bar A\), not the unweighted average of \(F/A\). Setting null-envelope fibers arbitrarily is harmless. The outer exterior distribution under the original \(A\)-reference is **unchanged** by the pushforward, since conditional normalization is the same \(Z_A\). Both bilinear histories remain independent and their common mean is preserved. Any shared direction can be chosen by an external pilot and checked on independent histories. Neither a pointwise sign division by the Pfaffian nor a new exterior marginal appears in this method.

## Exact variance difference and tilt diagnostic

For \(g=b^TF\) with a fixed native linear direction \(b\), let \(a_\pm=W_\pm A_\pm\), \(r_\pm=g_\pm/A_\pm\). In the common reference, the conditional variance removed for this orbit is
\[
  \frac{a_+a_-}{(a_++a_-)^2}(r_+-r_-)^2.
\]
It is zero if one branch has zero reference weight; the row at that branch is then zero. This is a positive-semidefinite covariance improvement for the whole vector by testing every \(b\). It also reduces the variance of an independent two-copy kernel through conditional expectation on the two distinct orbits; the projected kernel is exactly the original contraction on the pair of projected rows, with neither diagonal reuse nor dependent history. An arbitrary change of positive envelope, even one that pointwise lowers it, has no such guarantee for the other rows.

For the axial mirror \(y\mapsto-y\) write \(g=G+O\) for even \(G\) and odd \(O\), and \(W_\pm=e^{h_x x\pm h_y y}\). With \(t=h_y y\) and \(E_{\circ,h}\) the normalized orbit law reweighted by \(\cosh t\),
\[
 \bar g=G+\tanh(t)O,\qquad
 E_h g^2-E_{\circ,h}\bar g^2=E_{\circ,h}[\operatorname{sech}^2(t) O^2].
\]
This identity is under the physical Wilson-only conditional, before the absolute source envelope enters. Writing \(\rho=\|G\|_{2,0}/\|g\|_{2,0}\), \(h=|h_y|\), the genuine tilted RMS ratio is bounded by
\[
 \frac{\|\bar g\|_{2,\circ,h}}{\|g\|_{2,h}}
 \le e^{h/2}\sqrt{\cosh h}
          \left(\rho+\tanh h\sqrt{1-\rho^2}\right).
\]
Indeed the new orbit density relative to the untilted reference is \(\cosh t/E_0\cosh t\), and the full tilted density is bounded below by \(e^{-h}/E_0\cosh t\). Use the triangle inequality in the numerator and exact even/odd orthogonality at zero tilt. Hence a benchmark \(\rho\sim10^{-12}\) does not by itself predict comparable suppression at \(|h_y|\gg10^{-12}\). The exact formula allows a sharper bound by computing the actual \(E_0[(\tanh t)^2O^2]\), not the worst tilt over the disk. If the actual reference has \(0<A_{\min}\le A,\bar A\le A_{\max}\), then the ratio of projected to original reference second moments is at most \(A_{\max}/A_{\min}\) times the squared Wilson RMS ratio, since they are proportional to integrals of \(\bar g^2/\bar A\) and \(g^2/A\) on their respective physical orbit and link laws. These bounds are conditional; no uniform exterior suppression is asserted.

## Allocate verified sampling effort to the signed signal, not to envelope throughput

For a finite orbit partition into Bernstein cells \(C_i\), let \(R\) be the unchanged normalized positive orbit reference at this exterior and \(r=\bar F/\bar A\). Write \(m_i=R(C_i)>0\). Sample cell \(i\) with probability \(\pi_i\), then its exact conditional \(R(\cdot\mid C_i)\), and assign the vector weight \(m_i r/\pi_i\). The mean remains the full conditional reference mean. For fixed directions \(b_j\) and predetermined nonnegative evaluation weights \(\omega_j\), the sum of their second moments is
\[
 \sum_i\frac{c_i}{\pi_i},\qquad
 c_i=m_i^2\sum_j\omega_j E_R[(b_j^Tr)^2\mid C_i].
\]
Cauchy–Schwarz proves the exact optimum \((\sum_i\sqrt{c_i})^2\) with \(\pi_i^*\propto\sqrt{c_i}\); subtract the unchanged squared means to get summed variance. When all coefficients vanish the declared directions are identically zero. A reliable implementation uses a positive defensive floor \(\pi_i=(1-\epsilon)\pi_i^*+\epsilon m_i\), which yields second moment at most the optimum divided by \(1-\epsilon\) on the chosen directions, while \(m_i/\pi_i\le1/\epsilon\) guarantees that every native row stays in scope. If only validated upper bounds \(\bar c_i\ge c_i\) exist, the same construction with \(\bar c_i\) gives rigorous guaranteed bound \((\sum_i\sqrt{\bar c_i})^2/(1-\epsilon)\); it need not give the true optimum. Numerical estimates for \(c_i\) can guide ranking but do not give this upper bound. Exact cell masses or a valid exact/ratiometric weighting construction are required: an interval or a proposal acceptance certificate does not magically supply unbiased observed weights.

Thin strata or narrow true signal can dominate the Ward directional second moments despite favorably high acceptance. Conversely optimizing only \(b_1\) with no defensive floor may destroy estimates of \(b_2\): in a two-cell rational fixture with equal reference masses, \(b_1^Tr=(1,0)\) and \(b_2^Tr=(0,1)\), targeting \(b_1\) and using the defensive floor assigns the second cell probability \(\epsilon/2\), giving the second direction variance \(1/(2\epsilon)-1/4\) instead of \(1/4\). Thus acceptance improvements and one-reader variance reductions are not universal guarantees. This construction supplies exact local variance criteria, not ambient mixing, measurement, an interacting proof gate or score credit.
