# Finite calculation and the order of the quantifiers

The delicate step in [the comparison](README.md) is the choice
of one interval for **uncountably many** smearings before the
word and test bounds are fixed. Bare pointwise continuity
would give an interval for each word separately.

## 1. From all test functions to finitely many readings

Write $S$ for a set in a complex vector space. The device
[`Box S`](Box.lean) asks for finitely many vectors $x_j$
such that for **every** algebraic linear functional $L$,

$$
 \sup_{v\in S}|L(v)|\le \sum_j |L(x_j)|.
$$

Lean uses the inequality for each $v\in S$. Applying it
twice to the two partially evaluated linear maps proves
stability under [bilinear maps](Operations.lean), with
witnesses $b(x_j,y_l)$. This includes noncommutative
multiplication. [Finite sums, unions and words](Finite.lean)
use the same rule and the triangle inequality. The empty
product has its own witness $1$.

Fix a cutoff and period. A [panel](Panels.lean) with
integers $n,B$ consists of pairs $(V,f)$ for which

$$
  |L(V)|\le B\sum_{W\in\mathcal B_n}|L(W)|\quad\hbox{for every }L,
  \qquad p_{0j}(f)\le B\quad(0\le j\le n).
$$

Here $\mathcal B_n$ is a finite generating set of the label
space `Label.dim n` in the lattice filtration. Linear span induction gives the first condition
for every $V$ in that space with some $B$ depending on $V$.
Any finite label list has a common $n$ and $B$, with no
countability assumption on the coefficients. See
[`finite_labels`](Hull.lean) and the
[construction of the generators](../Span.lean).

For a generator $W$ the smear is a finite sum of derivative
samples times fixed observables. Each derivative list $\gamma$
in the support has length at most $n$. Otherwise the
filtration condition would put a nonzero coefficient in
`rawDim 0 = ⊥`. [`profile_norm`](Profile.lean) writes the
coordinate directions as vectors of norm at most one, so the
sample is bounded by $p_{0,|\gamma|}(f)$. This gives the
witnesses for $W$. For general $V$, apply the panel inequality
to the composition of a reading with the field map at fixed
$f$. This proves [`smear_box`](Smear.lean). Applying the
actual linear ordering map field by field, subtracting a
bounded scalar and multiplying in list order gives
[`plain_box` and `ordered_box`](Insertions.lean) for
**every** word in this panel of length $\le k$.

[`LocalScalar`](Offsets.lean) means such finite domination for
the scalar values. It follows from a scalar bound on each
individual panel at $(i,N)$. It holds for zero, the exact
plain and ordered means, and [finite samples](Samples.lean)
linear in the label with the indicated derivative bound.
[`averaged_interval`](Average.lean) also handles translations
averaged over $q_{iN}^4$ representatives with factor
$q_{iN}^{-4}$ for positive $q_{iN}$. This statement lets
the mesh and representatives vary. It does not require a
uniform total variation bound as $N$ increases. An arbitrary
set-theoretic function on tests need not be bounded on a
panel.

## 2. A finite set of mass continuities

At this fixed lattice let $P_v$ denote the polynomial
continuation of the **integrated** numerator at bare mass $m$
and let $Q=P_1$. The construction is given in
[the finite integral argument](../construction.md).
[`value`](Continuity.lean) is the linear functional

$$
  L_m(v)=P_v(m)/Q(m).
$$

[`polynomialMap`](../Amplitude.lean) extends a linear map on the
good insertions to the ambient algebraic space. This is
useful because the witnessing vectors $x_j$ need not be good
insertions. On every actual word [`value_expect`](Continuity.lean)
identifies the result with the original normalized expectation.
No interpretation as an integral is required for the extension
away from that subspace.

The reference vacuum is nonzero. Consequently $L_m(x_j)$
is continuous at zero for every witness and

$$
 |L_m(v)-L_0(v)|\le\sum_j |L_m(x_j)-L_0(x_j)|.
$$

This proves [uniform continuity at zero on the panel](Continuity.lean).
The same finite list bounds the zero-mass values by some $K$.
These constants may grow arbitrarily rapidly from one
lattice to the next.

## 3. Exact centring

The preceding calculation keeps the subtraction fixed.
For a one-letter word its reading changes by exactly the
change of its one-point function. To keep its old reading,
add that difference to the old subtraction. The formulas are
[`tiedScalar`](../Tied.lean) and [`follow`](Shift.lean).
For the respective original means this gives the true new
means. The one-letter calculation uses the nonvanishing of
the vacuum in [`Centred`](Centred.lean).

With error $\le t\le1$ on the panel, every proper subword has
new value bounded by $K+1$ and every participating singleton
has the same small error bound. Relax the scalar discrepancy
to $3t$ as in the general [scalar estimate](../Scalars.lean).
The total cost for a word of length $\le k$ is bounded by

$$
  (K+1)\big[(1+3t)^k-1\big]+t.
$$

For each fixed lattice, panel and $k$ choose $t>0$ making this
at most $1/(N+1)$, then take the continuity neighbourhood for
that $t$. See [`stable_near`](Response.lean),
[the error budget](Margin.lean) and [the two substitutions](Variations.lean).
The choice order is essential because $K$ can depend on $N$.

## 4. A band of admissible masses

At cutoff $N$ intersect the finitely many neighbourhoods for
$i,n,B,k\le N$, for both maps, both original subtractions
and their one-point versions. Intersect also the given
neighbourhood condition $A_N$ and the finitely many constraints

$$
  m\,\beta_{iN}^{\,j}/a_N \le 1/(N+1) \qquad(i,j\le N).
$$

Each holds near $m=0$ because the right side is positive.
Take a strictly smaller positive radius than the radius of
this intersection and the given cap. The resulting **closed**
segment $[0,r_N]$ works. See [`interval`](Choice.lean),
[`decay`](Intervals.lean) and [`band`](Band.lean).

Given a finite label set take the order from step 1, then
enlarge $B$ for the requested test bound. For large enough
$N$ the corresponding row and word length were included
in the intersection for **all** $i\le N$. Restriction to the
smaller test classes in the graph proves the two comparison
leaves. The $1/(N+1)$ is an error for the selected masses.
It gives no estimate of the size of the allowed interval.
