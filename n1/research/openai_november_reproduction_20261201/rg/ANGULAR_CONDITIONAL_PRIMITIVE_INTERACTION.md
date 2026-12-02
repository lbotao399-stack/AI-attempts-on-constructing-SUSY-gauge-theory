# Conditional interaction between separated native noise supports

Use the positive angular auxiliary for the actual retained-zero history, with \(L=3^d\le N\), \(h\asymp\beta^{-1}\) and common fine lower form \(H=\theta W_U+hI\). Fix the fine field, angular flags, tag seeds and all but two disjoint sets of independent primitive noises. Assume their full downstream dependence hulls are disjoint, each affecting at most a fixed number of terminal blocks. All native flags are recomputed. The actual likelihood precision and contact then split as
\[
 A(x,y)=A_{\rm rest}+P_1(x)+P_2(y),\qquad w(x,y)=w_{\rm rest}w_1(x)w_2(y),
\]
where \(P_i\) are the complete positive supported collapsed lifts; other terminal rows are unchanged. This splitting holds through tag switches as it concerns dependencies rather than differentiability. If disjointness fails at some stage, it is not legitimate to split the interacting maps or contacts in this way.

For any four endpoints \(x,x',y,y'\), interpolate each pair of endpoint lifts affinely with parameters \(s,t\in[0,1]\). Their angular positivity and common fine lower form are unchanged. Differentiating the signed-orientation-positive Pfaffian yields the four-corner log-likelihood difference as the double integral of
\[
 -\tfrac12\operatorname{Tr}
      (A_{s,t}^{-1}[P_1(x')-P_1(x)] A_{s,t}^{-1}[P_2(y')-P_2(y)]) .
\]
The contact terms cancel exactly. This interpolation is only a matrix comparison, not a redefinition of the native path.

Let the support distance be \(R\), and use \(\ell=\max(\beta,L)\). Conjugate by a Lipschitz weight constant on each support, with exponent \(c/\ell\), as in the [weighted angular argument](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md). After small choice of \(c\), the perturbed real part still dominates
\[
 M_{s,t}=H/2+(1-s)P_1(x)+sP_1(x')+(1-t)P_2(y)+tP_2(y')
\]
(the unaffected positive lifts may be discarded). In this metric the squared endpoint row cost, equivalently \(\|P^{1/2}M_{s,t}^{-1}P^{1/2}\|\), is bounded by \(C L\) via the terminal-row heat estimate (including its \(O(\beta L^3/V)\) correction). It is also bounded by the reciprocal of the endpoint's coefficient in \(M_{s,t}\), whenever nonzero. Each of the four rank-bounded cross terms therefore has absolute trace bounded by \(C e^{-2c R/\ell}\) times a product of the corresponding endpoint costs, with one exponential from each intervening weighted inverse. Since \(\int_0^1\min(CL,1/s)\,ds\le C'\log(2+L)\), one obtains the four-corner bound
\[
 \big|\log l(x,y)+\log l(x',y')-\log l(x,y')-\log l(x',y)\big|
 \le \epsilon_R,\qquad
 \epsilon_R=C\log^2(2+L)e^{-2cR/\ell}.
\]
This sharpens a direct bound using two unconditional \(O(L)\) row costs. For finitely many blocks per hull one may replace the constants by block-count factors, but no estimate for unbounded exposed sets is claimed.

The conditional joint density \(\nu(dx,dy)\), relative to the product primitive law, is proportional to \(l(x,y)\). Integrating the positive four-corner inequality over \(x',y'\) against the primitive law gives
\[
 e^{-\epsilon_R}\le \frac{d\nu}{d(\nu_X\otimes\nu_Y)}\le e^{\epsilon_R},
\]
where \(\nu_X,\nu_Y\) are its actual conditional marginals. For bounded functions of the separate noises the conditional covariance is at most \((e^{\epsilon_R}-1)\|F\|_\infty\|G\|_\infty\); one may center each function first, yielding the same statement with centered \(L^2\) norms by Cauchy–Schwarz under the product marginals. This is a same-exterior calculation in the true **positive angular** law. Averaging over the exterior adds a covariance of conditional means. It does not follow that the latter decays, and fixed-fine-field conditional division of the original signed polynomial is not justified at angular exceptional fields. Integrated angular restoration transfers bounded tests as a separate assertion.

For distinct terminal variance scores \(s_X=-r_X/2+\tfrac12\operatorname{Tr}(A^{-1}P_X)\), \(X\) in the first hull, anchor the other primitive variable \(y\) at any reference value. With \(x\) fixed the full endpoint block \(P_X\) occurs with coefficient one in the interpolation metric. Differentiating \(s_X\) along the second hull's affine replacement produces the same cross trace as above with only the second hull's endpoint-cost integral. The resulting oscillation is \(C\log(2+L)e^{-2cR/\ell}\), uniformly in \(x\). The analogous claim holds for \(s_Y\). Both scores are uniformly bounded by weighted accretivity and finite rank. The conditional covariance of original scores therefore obeys the same \(C\min(1,\epsilon_R)\) bound by comparison with their anchored one-variable functions. The exterior covariance of their conditional means is still present.

The exterior dependence of each variance score can be reduced to a localized proxy, not removed for free. Fix reference links and primitives outside a ball of radius \(r+O(L+\sqrt\beta)\) about \(X\) and replay the actual tags and angular flags. Within distance \(r\) all fine Wilson terms, angular flags and terminal lifts are unchanged, including \(P_X=V_X^*V_X\). Let the two corresponding angular precisions be \(A,A'\). Their difference has uniformly bounded norm and is supported both in rows and columns outside distance \(r\), after shrinking \(r\) by a fixed support halo. The resolvent identity gives \(V_X(A^{-1}-A'^{-1})V_X^*=V_X A^{-1}(A'-A)A'^{-1}V_X^*\). Weighted accretivity for each precision in its own lower form bounds each one-ended factor by \(C\sqrt\beta e^{-cr/\ell}\) in operator norm: the \(P_X\) side costs a fixed factor and the unmarked side uses \(H\ge hI\). Thus the error in the score proxy is at most \(C\min(1,\beta e^{-2cr/\ell})\), using the score's bounded range for small \(r\). The two-point problem reduces to ordinary correlations of bounded localized functions under the actual angular-history law once the radius exceeds \(O(\ell\log\beta)\); it is not a theorem that these correlations decay. A frozen-exterior proxy need not itself be gauge invariant. In a history representation whose primitive gauge action is local and equivariant, gauge averaging that bounded proxy over the finite site set preserves its uniform approximation to the gauge-invariant exact score.
