# Paying the spectator Pfaffian on a microscopic coherent-angle annulus

2026-12-11 14:12 UTC. Exact spectral comparison criterion for the shared original \(Z(m)/Z(0)\) dependency. Use a true Haar angular disintegration, retaining the actual Wilson and collar factors. No prevalence or score claim.

Let \(H(\theta)=\gamma_5D(\theta)\) on a real coherent-angle arc centered at \(\theta_*\). Suppose this actual arc has the uniform Wilson-kernel gap needed for the true derivative bounds
\[
 \|H'\|\le C/N,\qquad \|H''\|\le C/N^2.
\]
The distributed temporal holonomy coordinate gives precisely these local operator bounds when all time steps share the angle by \(1/N\). The Pfaffian factors at physical \(m\le N^{-2}\) are the actual \(m^2+(1-m^2)\lambda^2\) of the Hermitian eigenvalues, counted once per singular quartet.

Assume there is a fixed finite packet of \(k\) true neutral quartets, separated from its complement by a gap of order \(1/N\) throughout a slightly wider real arc of radius \(C_0/N\). Suppose their singular magnitudes satisfy
\[
 c|\theta-\theta_*|/N\le|\lambda_j(\theta)|
            \le C|\theta-\theta_*|/N
\]
there. The lower bound is a genuine same-history slope premise; for an exact neutral resonance a nondegenerate compressed \(P H'(\theta_*)P\) with gap on the complement is a sufficient perturbative supplier. Suppose the actual complement satisfies \(\sum_{\rm spec}|\lambda_j|^{-2}\le C V\) uniformly on this arc, \(V=N^4\).

Then the genuine spectator log Pfaffian has second derivative \(O(V/N^2)=O(N^2)\), **without** any bound on its first derivative and without dividing by the soft factors. To prove this, flatten the scalar \(f_m(x)=\log[m^2+(1-m^2)x^2]\) to an even constant below a fixed fraction of the hard gap, with a smooth transition a fixed fraction wide. On the separated spectrum this trace differs from the true spectator logarithm only by the constant packet contribution (and the fixed spin-color Pfaffian multiplicity). The flattened function has \(|f_m'(x)|\le C/(|x|+N^{-1})\) and divided differences
\[
 |(f_m')^{[1]}(x,y)|\le C[(|x|+N^{-1})^{-2}+(|y|+N^{-1})^{-2}].
\]
For comparable same-sign arguments this is the second-derivative bound; for separated magnitudes or opposite signs use the difference quotient and the two endpoint first-derivative bounds, including the flattened region. In an instantaneous eigenbasis the trace second derivative is the sum of \(f_m'(\lambda_i)(H'')_{ii}\) and \((f_m')^{[1]}(\lambda_i,\lambda_j)|H'_{ij}|^2\), valid also at degeneracy by continuous divided differences. Bound the squared row sums by \(\|H'\|^2\), and use \(\sum_i(|\lambda_i|+N^{-1})^{-2}\le C(V+kN^2)=O(V)\). This proves the asserted curvature bound, uniformly down to \(m=0\) on the spectator sector.

Suppose the Wilson angle and any varying collar/radial factors give a comparable \(O(N^2)\) negative log-curvature bound on the same arc (or a separately checked one-sided relative lower bound for the collar). For the distributed Wilson factor \(e^{\beta(A\cos(\theta/N)+B\sin(\theta/N))}\), it suffices that \(\beta\sqrt{A^2+B^2}=O(N^4)\). Compare the inner interval \(|\theta-\theta_*|\le c_0/N\) to an allowed one-sided annulus with \(|\theta-\theta_*|\asymp N^{-1}\) and length comparable to \(1/N\). Start from a maximizer of the spectator-plus-gauge weight on the inner interval and move along the sign of its first derivative to the corresponding annulus. Taylor's inequality loses at most a constant in its logarithm because the displacement is \(O(1/N)\). Thus no separate pointwise first-force or spectator density ratio is needed.

For \(m^2=N^{-4}r\), \(0\le r\le1\), the bound yields a contribution \(O(kr)\) to the **conditional expected microscopic tags** from the selected inner packet: its tagged numerator on the inner interval pays one factor \(N^{-4}r\) in place of a quartet factor, the other \(k-1\) factors are \(O(N^{-4})\), and the annulus denominator has all \(k\) factors \(\gtrsim N^{-4}\) and comparable angular length. This is integrable in \(dr/r\) at the physical endpoint. Angular width only of order \(1/N\) suffices for this pressure purpose; extra width would improve the rarity but is not necessary.

The real constraints are the existence and coverage of such actual nonflat conditional resonances, the hard inverse-square trace estimate uniformly on the specific arc, and the true collar/radial behavior. Configurations not covered by separated packets or with persistent protected roots are not estimated. No deduction of native \(Z(m)/Z(0)=O(1)\) from those unproved assumptions is made.
