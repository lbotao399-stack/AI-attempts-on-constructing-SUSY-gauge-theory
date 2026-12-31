# A necessary pointwise signal away from all contact terms

[Guide](README.md) · [Short-distance tests](THRESHOLD.md) · [Positive-mass comparison](MASS.md) · [Audit](VERIFY.md)

Write $E_n(x,y)$ for the normalized signed expectation of the
two mixed bilinears, lower then upper, at the indicated sites.
This is the actual `Paper.expectation` before the position sum.
Use the article's chosen representatives $p_x,p_y$ and the
Euclidean distance $d=\|p_x-p_y\|_2$, with no periodic minimization.

Suppose the regulators obey `Ordered.Regulators.Scaling` and the
finite short-distance input `Free.LatticeShort` holds. Then there
is a **single** $\delta>0$ such that for every $\epsilon>0$ and every
$M\ge0$, at every sufficiently late regulator there are two sites with

\[
 (p_y)_3<0<(p_x)_3,\qquad M a_n < d < \epsilon,\qquad
 d^6\log^2(d)\,|E_n(x,y)|>\delta .
\]

See [`Ultraviolet.necessary`](ChargeLimit/UltravioletLiteral.lean).
The pair of sites may depend on the regulator. Both the outer
radius and the number of excluded lattice spacings can be chosen
**after** the constant. Their associated threshold can depend on
both choices. The conclusion is a necessary condition under the
stated short-distance input. The input itself remains open.

## Three routes to the same conclusion

* [`separated_sites`](ChargeLimit/UltravioletTail.lean) uses the
  finite two-point comparison at half the absolute free mean,
  together with the matched multiplier and positive probe. Neither
  the four-point estimate nor convergence of the lattice functionals
  is used.
* [`grid_necessary`](ChargeLimit/UltravioletLiteral.lean) uses the
  corresponding input on the original two-index table, without
  selecting a subsequence. For each $\epsilon,M$ the conclusion holds
  for all sufficiently late outer periods and then for all sufficiently
  late inner indices, with the latter threshold allowed to depend on
  the period.
* [`from_ordered`](ChargeLimit/UltravioletOrdered.lean) starts from
  convergence of the ordered table and a nonzero limit of
  `pairAt` at exponent two along any positive sequence tending to
  zero. A complex compactly supported negative-time profile is
  sufficient. The argument does not need a free reference value.

## Why the exponent is six

Let the fixed two-profile product be
$F(u,v)=(\operatorname{reflect}g)(u)g(v)$.
The unnormalized profiles at physical scale $r$ have no dilation
prefactor. [`scaled_read`](ChargeLimit/UltravioletScale.lean)
gives the exact normalized measurement

\[
 \sum_{x,y}(a_n/r)^8 F(p_x/r,p_y/r)
     \left[r^6\log^2(r)\,E_n(x,y)\right].
\]

Two volume elements give $r^8$ and the required measurement carries
$r^{-2}\log^2 r$. [The matching proof](ChargeLimit/UltravioletSignal.lean)
bounds the absolute measurement below at each sufficiently small
probe scale in the prescribed sequence, after taking the regulator
sufficiently late for that scale. In particular $a_n/r\le1$.
The [localized mesh bound](ChargeLimit/UltravioletMesh.lean) at
spacing $a_n/r$ is independent of the number of sites. It forces
the expression in brackets to be bounded away from zero at an
actual nonzero sample of $F$. No positivity of the point values
is used.

By [compact support before reflection](ChargeLimit/UltravioletSites.lean)
there are constants $b,B>0$ with both times at least $br$ from the
reflection plane and the two positions at most $Br$ from the origin.
Hence $2br\le d\le2Br$. Once $(2B)^2 r\le1$ and $r\le1$, this gives
$d^2\le r$, so $\log^2 r\le4\log^2 d$. The
[distance estimate](ChargeLimit/UltravioletDistance.lean) now
transfers the lower bound to $d^6\log^2 d$. Choose a sufficiently
small fixed $r$ and only then use $a_n\to0$ to enforce $M a_n<d$.
This explains the order of the limits in
[`annulus`](ChargeLimit/UltravioletAnnulus.lean).

## Consequences for proposed bounds

1. [`power`](ChargeLimit/UltravioletPower.lean) excludes every
   uniform bound $|E_n|\le C d^{-\alpha}$ with $\alpha<6$ on these
   separated points. Removing any fixed number of near neighbors
   does not help. A term supported exclusively on coincident points
   cannot account for this signal.
2. [`absolute_growth`](ChargeLimit/UltravioletGrowth.lean) shows
   that even the infimum over positive comparison masses must tend to
   infinity for this pair. This poses no contradiction to a uniform
   continuity bound on ordered test functions.
3. With the **additional** bounded ratio condition of
   [`window_iff`](MASS.md), let $Y_\pm$ be the two absolute row sums
   of the bare mixing matrix for the bilinears. Grading leaves only
   the bilinear columns. [`bare_growth`](ChargeLimit/UltravioletRows.lean)
   forces $N^4Y_-Y_+\to\infty$, since each of the two row bounds at
   price $N$ is $(6N^2+6)Y_\pm$.
