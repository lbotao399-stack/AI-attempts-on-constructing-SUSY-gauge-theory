# A volume-independent bound on the gauge response

[Trace identity](LINEARTRACE.md) · [Inverse](FREEINVERSE.md) · [Cutoff](CUTOFFSHIFT.md) · [Ward identities](TRANSVERSE.md) · [Verification](VERIFY.md)

Let $G_N$ be `Fluctuation.gaugeForm c N`. Use the counting measure
on coarse links and the three real colour components, with
$\|A\|_2^2=$ `Forest.mass A`. Then
[`FreeHessian.gauge_bound`](ChargeLimit/VertexMix.lean) proves

$$
 \forall c\ \text{admissible},\quad \exists C>0\quad
 \forall N\ge 1,\ A,B,\qquad
 |G_N(A,B)|\le C\|A\|_2\|B\|_2 .
$$

The [exchange theorem](EXCHANGE.md) identifies $G_N(A,A)/2$
with the actual first correction to the integrated Schur response
at **each** period. No factor of the volume occurs in $C$.

## Counting and matrix inequalities

For a real fine velocity $Z$, set $D_j=\partial_t^j B(tZ)|_{t=0}$
in the notation of [the reduction](LINEARTRACE.md). Let $M$ bound
the sum of the norms of the first two derivatives of a single
plaquette Hessian entry at zero. The two free probes restrict
to a finite set of [binary masks](ChargeLimit/VertexMask.lean).
This gives one $M$ across all lattices, including the smallest one.

* One plaquette involves at most twelve free indices, hence at most
  $144$ ordered pairs. Each free link occurs on six plaquettes.
  The square of a sum of six summands costs a factor of six.
* Summing the squared local sup norms costs at most six times
  the total squared coordinate norm, by incidence counting.
  [The resulting estimates](ChargeLimit/VertexGlobal.lean) are
  $\sum |(D_2)_{ij}|\le 144\cdot6 M\|Z\|_2^2$ and
  $\sum (D_1)_{ij}^2\le6\cdot144\cdot6 M^2\|Z\|_2^2$.
* The symmetric covariance $R=H^{-1}$ has absolute row and column
  sums bounded by $r=4L.\mathrm{total}$. Weighted Cauchy–Schwarz
  [bounds](ChargeLimit/VertexSchur.lean) $\|RD_1\|_F^2$ by
  $r^2\|D_1\|_F^2$. Pairing $(i,j)$ with $(j,i)$
  [bounds](ChargeLimit/VertexTrace.lean) the absolute trace of
  $(RD_1)^2$ by $\|RD_1\|_F^2$. The other trace uses
  $|\operatorname{tr}(RD_2)|\le r\sum|(D_2)_{ij}|$.

[`trace_bound`](ChargeLimit/VertexBound.lean) combines the estimates.
[`shell_bound`](ChargeLimit/VertexEnergy.lean) transfers them through
the linear minimizing extension. [`diagonal_bound`](ChargeLimit/VertexPower.lean)
includes the cutoff shift. The parallelogram identity and polarization
applied to $\|B\|_2 A$ and $\|A\|_2 B$ give the mixed estimate with the
same constant. Zero velocities are handled directly.

This controls the family of gauge coefficients. The proof gives
neither a uniform remainder for extracting them at finite $\beta$
nor a bound on the massless Pfaffian contribution. It does not
assert convergence as $N\to\infty$.
