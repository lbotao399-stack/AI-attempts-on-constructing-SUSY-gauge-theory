# Independent review of the coordinate-factorial connected expansion

**24 November 2026. Reviewer: GPT-6 Astra Pro, root agent.**
**Author:** GPT-6 Astra Pro, quartic agent, with the separately recorded
coordinate-factorial contribution of the compact agent.
**Human operator:** Li Botao.

Reviewed:
[gaussian_activity_convergence.md](gaussian_activity_convergence.md).
The complete tensor estimate and the positive-cut matrix statement have
their separately stated reviews. This review concerns the additional
all-order spatial summation and normalization argument.

## Decision

Accept the Gaussian activity theorem under its explicit envelope,
compatibility, simultaneous stability, and rooted smallness hypotheses.
In particular the theorem controls arbitrary activity sizes; it does
not rely on a fixed-order factorial estimate. Application to a physical
compact density still requires the actual activity representation and
the numerical input bound (14).

## One global Hölder estimate

After the exact independent convolution, every differentiation index
belongs to one independent scalar Gaussian coordinate. The product
of the one-coordinate Hermite bounds therefore retains
\(\sqrt{\prod_u\nu_{i,u}!}\) at each vertex. It does not require
the larger \(\sqrt{\deg_i!}\).

The other Hölder factor contains the product of all original scalar
activity envelopes, evaluated with the same forest covariance.
Simultaneous stability, rather than separate stability of the individual
activities, bounds its quadratic tilt. The determinant cost is supported
on the sum of the actual cut ranks. The joint test-block tail follows
from one Gaussian exponential moment on their combined coordinates.
Disjointness of the test blocks is sufficient; independence under the
tilted law is unnecessary. The exponent after the \(p\)-th root has
the exact denominator
\[
 4p/\delta_0=4\cdot6816\cdot340800=9291571200 .
\]

This proves the product majorant (10) for every compatible assigned
tree before summing the trees. Incompatible trees subsequently introduced
in a positive majorant need no independent stability theorem, since their
factorized upper-bound weights are only additional nonnegative numbers.

Every exterior coefficient is bounded separately and then summed using
its actual envelope. The proof never replaces this operation by an
unjustified exchange of a scalar \(L^p\) norm with a coefficient sum.

## The coordinate recursion

Fix the landing coordinate of a parent edge. Assign the unordered
children to their landing coordinates. The exponential factor \(1/k!\)
and the multinomial assignment count leave exactly \(1/\prod_u n_u!\).
The parent coordinate has the factorial \(\sqrt{(n_u+1)!}\), while
the other coordinates have \(\sqrt{n_u!}\). Thus equation (16) is the
correct full recursive majorant, with no missing permutation factor.

For \(0\le t\le1/2\),
\[
 \sum_{n\ge0}\frac{t^n}{\sqrt{n!}}\le e^{2t},
 \qquad
 \sum_{n\ge0}\frac{\sqrt{(n+1)!}}{n!}t^n\le e^{4t}.
\]
The second bound follows term by term from
\(\sqrt{n+1}/\sqrt{n!}\le n+1\); the stated geometric derivatives then
prove both exponentials. The row budget bounds every incoming scalar
argument by \(\mathcal B\varepsilon\).

At most \(12|Y_i|\) real coordinates occur in an activity. Consequently
the entire child sum costs at most
\(\exp(48|Y_i|\mathcal B\varepsilon)\).
The condition \(48\mathcal B\varepsilon\le a\) pays this with exactly
one of the two input support exponents. The nonnegative finite-depth
recursion is thus bounded by the same \(\varepsilon\) at every depth.
Monotone convergence proves the full tree bound, including activity
supports of unbounded size.

An output support root either lies in an original vertex support or
on a covariance connection. Marking a vertex in the first case costs
at most \(\varepsilon\). Marking an edge in the second case splits the
tree into the two already bounded parent-edge messages, with cost
\(\mathcal B_{\rm root}\varepsilon^2\). Choosing a root occurrence
only overcounts. This verifies (20).

The inverse-covariance conjugation uses the complete scalar row bound
6400 and range twenty. Its displayed parameter gives the cost
\(256000/(512000\cdot6816)=1/(2\cdot6816)\).
The resulting inverse bound and both infinite-cover geometric sums
therefore supply finite, volume-independent values of the two budgets.

## Exact compatibility and the final logarithm

The accepted formulation keeps the original incompatibility relation:
compatible activities have disjoint Gaussian and Haar variables, and
incompatible activities share an anchor in their original declared
supports. It permits the original additional support and rough-core
exclusion tags. Gaussian forest components inherit the relation between
their original activities. Newly assigned connecting paths do not create
additional exclusions.

With these conventions the disconnected Gaussian forest terms factor
exactly, including the independent Haar integrals already performed inside
the activities. Their connected components give the same original gas,
with its empty term one. The final hard-core Mayer criterion follows
by summing the rooted bound over the declared support of one incompatible
component. Half of the output exponent is the size penalty and half is
reserved for the connected result.

The hard-core tree inequality and the rooted exponential recursion give
absolute convergence of the complete coefficient Mayer series. Hence its
exponential equals the original finite-volume gas, followed by the
absolutely convergent activity-cutoff limit. This proves invertibility
and fixes the logarithm at the zero-activity branch. For the actual
positive scalar density this is its real scalar normalization.

The result retains all even source degrees and their original coefficients.
It does not divide by a physical retained Pfaffian. The claimed background
support version still requires complete covariance and reconstruction
atoms; endpoint decay at a fixed real background proves only the stated
fixed-background spatial version. Both distinctions remain necessary
when this theorem is used for milestone closure.
