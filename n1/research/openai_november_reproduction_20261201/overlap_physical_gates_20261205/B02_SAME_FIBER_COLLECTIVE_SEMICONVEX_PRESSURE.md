# B02: same-fiber collective core eliminates the exponential weight comparison

Work in the genuine \(\Omega\) of B02_MANY_MARK_TRUE_HAAR_FIBERS_AND_PRESSURE.md, with original Haar, Wilson action, and positive collar, and with the actual measured one-star contact and fixed-chirality four-row source of B02_MANY_MARK_SAME_HAAR_CHIRAL_FIRST_RAW_BOUND.md. For each fixed native hyperplane and spectator coordinate \(\xi=(u,z)\), the quaternionic coordinate \(h=(V/K)Y\) ranges in the original \(B_{c\epsilon}\subset\mathbb R^4\). Set
\[
 R=c_0\min\{\epsilon,\,[K(1+\beta)]^{-1/2}\},
 \qquad L=V^{-1}+\epsilon^2 K/V.
\]
All constants can be chosen independent of \(N,K,\beta,\epsilon,\xi\) in the preceding common-contour collar. For \(0<s\le R\), with \(d\mu_\beta\) the actual fixed-exterior Wilson/collar/Haar measure,
\[
 \frac{\int_{\Omega,\,|Y|\le (K/V)s}p_0\,d\mu_\beta}
      {\int_\Omega p_0\,d\mu_\beta}\le C(s/R)^6 ,
\quad
 \frac{\int_{\Omega,\,|Y|\le(K/V)s}G_{J_{\rm star}}\,d\mu_\beta}
      {\int_\Omega p_0\,d\mu_\beta}
 \le C(s/R)^4\left[(s/R)^2+\frac{V^2 L}{K^2R^2}\right].
\]
No factor \(\exp(CK\epsilon+C\beta K\epsilon^2)\) occurs in these upper bounds. The denominator is the actual entire bare \(\Omega\) denominator, not a different measure or clean anchor. The original \(b^{-2}\) factor in the physical comparison is separate. For \(\epsilon\asymp(1+\beta)^{-1/2}\) and \(K\asymp N\), the bare collective core is narrower by \(\sqrt K\) than the full fiber. At this scale the bracket coefficient is \(O(V(1+\beta)/K+V)\), so this is not by itself an improvement of the polynomial coefficient over the earlier pure power \((s/\epsilon)^4\); it trades scale against the exponential and does not establish ambient reflection positivity.

## Actual log-weight curvature

Let \(\phi_\xi(h)\) be the real log of the actual product Haar exponential-chart densities, the original varying plaquette weights, and the exact reduced hard Pf magnitude, pulled back by \(w_\xi(h)\). Exclude the four-dimensional IFT Jacobian here: it has two fixed positive bounds and is multiplied back in both integrals. All untouched exterior weights are constant in \(h\) and cancel.

In each \(w\) coordinate the first and second derivatives of log Haar and the log of the smooth strict-interior collar cost \(O(K)\), by smooth bounded derivatives on the fixed compact chart. The Wilson contribution costs \(O(\beta K)\), since a shifted link depends on at most four actual mean components with bounded derivatives, each touched plaquette has bounded degree, and only \(O(K)\) plaquettes move. For the hard Pf, take the exact complement determinant \(F(w)=I+L(w)JGJ\) from the weighted line argument of the previous packet. On a uniform fixed-radius complex neighborhood of the real small common-contour chart, \(\|L(w)JGJ\|<1/2\). Its true contour insertion is supported on the \(O(K)\) links and has uniformly bounded operator norm and trace norm \(O(K)\); the scalar derivatives in each fixed direction have trace norm \(O(K)\) by the same contour or vector-valued Cauchy on a smaller neighborhood. The analytic trace log has magnitude \(O(K)\) there, since \(|\mathrm{Tr}\log(I+A)|\le 2\|A\|_1\) when \(\|A\|<1/2\). Cauchy then also gives first and second derivatives \(O(K)\); the real part supplies the log magnitude, with the fixed Pf exponent. No Pf phase or soft zero is discarded from the hard proof.

The same contour-based Cauchy estimate for the rescaled map \(H_\xi=(V/K)Y\) gives uniform \(\|D_w^2H_\xi\|=O(1)\), using the bounded rank-four dressed line estimate, independently of the number of independent spectators. Differentiating the IFT identity twice bounds \(D_hw_\xi\) and \(D_h^2w_\xi\) uniformly. Thus by the chain rule
\[
 D_h^2 \phi_\xi(h) \succeq -\Lambda I,\qquad
 \Lambda=C K(1+\beta),
\]
throughout the actual centered h-ball. In particular this does not assume that \(D_h\phi_\xi(0)=0\). The local fixed-radius analytic neighborhood is required only for hard and Schur derivatives, not for a holomorphic extension of the smooth collar.

## Radial comparison with arbitrary linear slope

For a real log-density \(\phi\) with \(D^2\phi\succeq-\Lambda I\) on \(B_R\), \(F(h)=\exp(\phi(h)+\Lambda |h|^2/2)\) is convex (positive exponential of a convex function). Its spherical mean \(a(r)\) is nondecreasing: extend to negative \(r\), integrate each convex function \(F(r\theta)\), and use evenness of sphere measure. Hence for \(d=4\) and \(t\ge0\),
\[
 \int_{B_s}|h|^tF(h)\,dh\le(s/R)^{d+t}
 \int_{B_R}|h|^tF(h)\,dh.
\]
This is exactly a dilation and uses no derivative at the center. Also
\[
 \int_{B_R} |h|^2 F(h)\,dh
 \ge \frac{d}{d+2}R^2\int_{B_R}F(h)\,dh
\]
by increasing \(a(r)\) and the covariance of the two increasing functions \(a(r)\) and \(r^2\) under the radial base measure \(d r^{d-1}/R^d\). On \(B_R\), \(e^\phi\le F\le C e^\phi\) with \(\Lambda R^2\le C\). Apply these comparisons separately to the two raw weights \(|h|^2\) and \(1\), treating the actual pulled-back h-Jacobian by its bounded ratio. Bare small-mode weight is comparable to \((K/V)^2|h|^2\); the chiral raw majorant is \(C[(K/V)^2|h|^2+L]\). Integrate each fiber against the original spectator measure; the same bounds hold after integration because the constants are uniform and each \(B_R\) denominator is contained in the original fiber.

## Scope and sharpness

Even for \(\phi=-c\beta K |h|^2\), typical collective radius is of order \((\beta K)^{-1/2}\), not \(\epsilon\). On a thermal outer fiber (fixed dimension four) one cannot expect the original \((s/\epsilon)^6\) with absolute constants from an absolute Hessian bound alone: set \(s\asymp(\beta K)^{-1/2}\) in the Gaussian example and the actual fraction stays bounded away from zero while \((s/\epsilon)^6\asymp K^{-3}\). An original-chart probability or a useful improved physical mixed-source anchor would need actual information about the full ensemble. This estimate is one-sided and conditional; it proves neither abundance of such exteriors nor the full physical B02 gate.

If one deliberately also takes the independent native fluctuations at the smaller collective scale, the first raw coefficient improves to O(V(1+β)/K) by substituting ε≈R≈[K(1+β)]^−1/2, still on the same corresponding Ω and without an exponential comparison. That narrower Ω is not claimed to have adequate weight in the unrestricted ensemble.
