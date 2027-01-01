# Uniform stationary section for two-link blocking

[Construction](CONSTRUCTION.md) · [Inverse and response](GREEN.md) · [Chart Hessian](SMALLCHART.md) · [Relative gauge](FOREST.md) · [Classical Schur form](WHITNEY.md) · [Verification](VERIFY.md)

[`Chart.stationary_section`](ChargeLimit/DampTheorem.lean) proves
the existence and locality part of the
[stationary chart argument](../native_referee_source_packet130_20261230/PR1639-target-hard-two-actual-stationary-chart-and-flat-Schur-kinetic-metric-dec30.md)
using the original SU(2) plaquettes. The coordinates, tree, and weight
are those of [the small-field estimate](SMALLCHART.md).

## Uniform quantifiers

For each article cutoff $c$ there are positive $\delta,r,M,D$,
$0<q<1$, and a family $P_{N,s}$. For **every** positive period
$N$, $|s|\le r$ and coarse real link coordinates
$\|A\|_\infty\le\delta$, put $X=P_{N,s}(A)$. Then

* $\|X\|_\infty\le r$ and $\|X\|_\infty\le M\|A\|_\infty$.
  The group field has identity tree links and
  `fermionLinks (field X) = Tree.lift A 1`.
* The gradient of $S_s$ projected on **all** free entries vanishes.
  This is the only stationary point in the box on that coordinate
  fiber. Every competitor $Y$ there has
  $S_s(Y)\ge S_s(X)+\sum_i(Y_i-X_i)^2/256$.
* $P_{N,s}$ is $M$-Lipschitz in maximum norm. If the prescribed
  crossing data `seed N A` and `seed N B` agree throughout the
  radius-$n$ cube about component $i$, then
  $|P_{N,s}(A)_i-P_{N,s}(B)_i|\le Dq^n\|A-B\|_\infty$.
  A cube uses integer displacements of at most $n$ in each **fine**
  direction, reduced modulo $2N$, and includes all colors and
  orientations.

The case $s=0$ is classical. At $s=4/\beta$,
[`Bounds.greatest`](ChargeLimit/DampSection.lean) applies to the
original `Paper.wilsonWeight`, including its cutoff product.

## How the proof avoids a hidden volume factor

Write $V$ for the fixed crossing coordinates and $Z$ for a free
correction. On the chart the Hessian has free lower bound $1/128$
and a mixed upper bound with constant $C$. For
$\eta=1/(128C^2)$ the map
$Z\mapsto Z-\eta\nabla_{\rm free} S_s(V+Z)$ contracts Euclidean
distances by $\rho=\sqrt{1-\eta/128}<1$
([`Bounds.contraction`](ChargeLimit/DampStep.lean)).
Precompose this map with componentwise clipping into $[-r/2,r/2]$
and zeroing the reserved entries. This gives an everywhere-defined
map $T_V$ when $\|V\|_\infty\le r/2$.

[Finite propagation](ChargeLimit/DampPropagation.lean) shows that
$T_V^n$ at $i$ only reads the radius-$n$ cube. Replace one input
outside that cube by the other **before** using the Euclidean
contraction. At most $12(2n+1)^4$ entries differ after replacement.
[`Bounds.iterations`](ChargeLimit/DampPowers.lean) obtains

$$
 \|T_V^n(X)-T_V^n(Y)\|_\infty
 \le 12(2n+1)^2\rho^n\|X-Y\|_\infty .
$$

The [summable bound](ChargeLimit/DampGain.lean) gives convergence
from every starting point and a [residual estimate](ChargeLimit/DampLimit.lean).
Comparison with zero boundary data gives $\|Z\|_\infty\le K\|V\|_\infty$
with $K$ independent of $N$. Taking $\delta=r/(4(1+K))$ proves the
[clipping is inactive](ChargeLimit/DampInterior.lean). Comparison
after $n$ iterations at equal local data then gives the
[exponential spatial estimate](ChargeLimit/DampTail.lean).

All conclusions are local to the anchored chart. They do not bound
the mass of other chart regions in the full path integral or give
a uniform-in-volume quantum expansion.
