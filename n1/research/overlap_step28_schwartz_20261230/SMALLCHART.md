# A volume-independent chart estimate for the constrained Wilson action

[Construction](CONSTRUCTION.md) · [Stationary section](STATIONARY.md) · [Relative tree gauge](FOREST.md) · [Actual extrema](OPTIMUM.md) · [Whitney extension](WHITNEY.md) · [Verification](VERIFY.md)

This addresses the nonlinear small-field Hessian assertion of
[the stationary chart note](../native_referee_source_packet130_20261230/PR1639-target-hard-two-actual-stationary-chart-and-flat-Schur-kinetic-metric-dec30.md)
(blob `adc77a45b2c1730dcffd7e24e9573cfada92701f`).
The chart is the ordered product of the article's three Pauli
rotations, with tangent generators $T_a=-i\sigma_a/2$.
The norm of an array is the maximum absolute real component.
Write $|Y|_2^2=\sum_i Y_i^2$ with **no** volume factor.

## The estimate

Let $U(X)$ denote the fine field represented by $X$. For active
fine plaquettes $p$ put $P_p=P_p(U(X))$. Define

$$
 S_s(X)=4\sum_p(1-\tfrac12\operatorname{Re}\mathrm{Tr}\,P_p)
            -s\sum_p\log c(P_p).
$$

[`Chart.uniform`](ChargeLimit/ChartUniform.lean) proves that for any
article cutoff $c$ there exist $\delta>0$ and $C\ge1$ **before**
choosing the positive coarse period $N$. Whenever $|s|\le\delta$
and $\|X\|_\infty\le\delta$, every cutoff factor is positive,
$S_s$ is twice continuously differentiable at $X$, and

$$
 \frac1{128}|Y|_2^2 \le D^2 S_s(X)[Y,Y] \le C|Y|_2^2
$$

for every free direction $Y$. If also $\|X+Y\|_\infty\le\delta$,

$$
 S_s(X+Y)-S_s(X)\ge DS_s(X)[Y]+\tfrac1{256}|Y|_2^2 .
$$

`Free` means zero entries on the tree and on the retained crossing
links. `Fiber A X` requires these fixed entries to equal the seed
at prescribed coarse coordinates $A$. [`Fiber.fixed` and
`Fiber.product`](ChargeLimit/ChartSeed.lean) prove the actual group
constraints, including the two-link product. The action at $s=0$
is the classical Wilson cost. For $s=4/\beta$ and $\beta>0$,
[`Bounds.weight`](ChargeLimit/ChartWeight.lean) gives

$$
 S_{4/\beta}(X)=4\,\#\{p\}-\frac4\beta
   \log \mathrm{wilsonWeight}(\beta,c,U(X)).
$$

Consequently any free stationary point in the box is unique in
its coordinate fiber. The log weight at such a point exceeds the
log weight at another point of that fiber in the box by at least
$\beta |Y|_2^2/1024$ for displacement $Y$ (`Bounds.maximum`).

## Checking the constants

* Each [square](ChargeLimit/ChartSquare.lean) uses the same function
  of $s$ and twelve real components. [Continuity](ChargeLimit/ChartBounds.lean)
  gives a local Hessian error at most $1/1024$ in bilinear operator
  norm, and a finite bound $B\ge1$ on the Hessian.
* [`incidence`](ChargeLimit/ChartCount.lean) charges each component
  six times, also for $N=1$. Summing [the exact second
  variations](ChargeLimit/ChartHessian.lean) gives $C=6B$ and
  diagonal error at most $(6/1024)|Y|_2^2$.
* [`Bounds.flat`](ChargeLimit/ChartFlat.lean) identifies the
  unperturbed Hessian with one half of `Tree.kinetic` by the
  independent quadratic limit for the group paths. The uniform
  [tree estimate](FOREST.md) gives at least $|Y|_2^2/64$. Subtracting
  the error leaves more than $|Y|_2^2/128$.
* [`Bounds.quadratic`](ChargeLimit/ChartMinimum.lean) proves the
  finite displacement estimate by two mean value identities. It
  only uses the segment in the box.

This controls a neighborhood of the identity on the anchored
fiber. It supplies no smallness estimate for arbitrary admissible
fields, no global maximizer selection on a large torus, and no
uniform cluster expansion.
