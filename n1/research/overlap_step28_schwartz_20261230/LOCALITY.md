# Locality of both ends of the physical link derivative

[Centered equations](CENTERED.md) · [Raw equations](EQUATIONS.md) · [Mass comparison](MASS.md) · [Construction](CONSTRUCTION.md) · [Audit](VERIFY.md)

For a link derivative, small matrix elements at large **row to
column** separation alone would allow a large diagonal far from
the varied link. [`Tail.rooted_bound`](ChargeLimit/TailKernel.lean)
controls the distances of both endpoints to the varied root.
[`derivative_rows`](ChargeLimit/TailRange.lean) pays for the sum
over the entire second endpoint of a cross contraction. Both
statements are proved for the physical matrix in `Paper`.

## Uniform constants

Use the maximum torus distance $d$ in coarse lattice units. In
distances a component denotes its site. Write
$r=1023/1024$, $\eta=-(\log r)/2$, $F=e^{4\eta}$,
$R(m)=e^{-\eta m/4}$ and
$s_a=\|\operatorname{ad}(i\sigma_a)\|_{2\to2}$ in the fixed
three-dimensional color representation. Set $K_a=65552(2s_a)$.
The rate, prefactors and the positive convergent sum

\[
 T=\sum_{j\ge0}192(j+1)^4 R(j)
\]

are independent of the period, location of the seams and gauge field.

For any regular coarse field the overlap satisfies
$|D_{pq}|\le256 F e^{-\eta d(p,q)}$. At every fine field of
nonzero Wilson density, for **either** fine orientation at $x$
on **each** axis, let $D'$ be
[`Equation.dirac`](ChargeLimit/EquationOverlap.lean) at the
corresponding `Equation.coarse` edge and color $a$, with any
antiperiodic cut. Then

\[
 |D'_{pq}|\le K_a F
 e^{-\eta(d(p,x)+d(q,x))/2}.
\]

For any sets of components $B,E$ at distances at least $m,n$
from $x$, respectively, we obtain

\[
 \sum_{q\in B}|D_{pq}|\le 256 F T R(m) \quad (p\text{ at }x),
 \qquad
 \sum_{p\in B,q\in E}|D'_{pq}|\le K_a F T^2 R(m)R(n).
\]

The [ordinary estimate](ChargeLimit/TailReserve.lean) uses the
same distance convention. Taking $n=0$ allows every component in
the second sum. Counting uses an
[injection of a shell](ChargeLimit/TailShell.lean) into the
product of a box of side $2j+1$ and 12 spin-color choices, so it
also works at a half-period and on small tori. The
[radial sum](ChargeLimit/TailSeriesMass.lean) can be taken before
choosing a lattice.

## Proof of the derivative estimate

1. Use the article band for the Hermitian Wilson matrix $H$.
   It gives $\|H\|\le16$ and $\|X\|\le511/512$ for
   $X=1-H^2/256$. [Differences of powers](ChargeLimit/TailPower.lean)
   satisfy $\|\Delta X^j\|\le1024r^j\|\Delta X\|$ for two
   such matrices, with $\|\Delta X\|\le\|\Delta H\|/8$.
   Each step keeps the order of multiplication.
2. The [tail of the binomial series](ChargeLimit/TailSeries.lean)
   after the first $k$ terms has norm at most $512r^k$ and
   difference at most $131072r^k\|\Delta H\|$. The
   [corresponding projector error](ChargeLimit/TailProjector.lean)
   has Lipschitz constant $65552r^k$ by multiplying the tail by
   $H/32$. This two-point argument needs no segment of safe matrices.
3. Where the degree-truncated projector entry stays constant,
   [pass to the derivative](ChargeLimit/TailEntry.lean) on the
   actual gauge path at zero. Its Wilson velocity has
   [norm at most](ChargeLimit/TailVelocity.lean) $2s_a$.
   The [jump estimate](ChargeLimit/TailHop.lean) includes the
   antiperiodic seam signs. Local admissibility of the path
   follows from the Wilson support.
4. By the [finite propagation theorem](ChargeLimit/TailStrict.lean)
   applied to the polynomial, its entry is fixed if the ball
   around $p$ of radius $1+2k$ misses either endpoint of the edge.
   It vanishes if $q$ lies outside that ball. The physical root
   is an endpoint for both choices of orientation. Use
   $k=\max(0,\lfloor d/2\rfloor-1)$, with the constant polynomial
   at $k=0$. This gives [the one-sided estimates](ChargeLimit/TailPoints.lean)
   both from the root and across the entry. The ordinary estimate
   uses the article's near and far bounds.
5. Since $CD'$ is skew and $C$ is a signed permutation within each
   site, [exchange the endpoints](ChargeLimit/TailSwap.lean)
   without loss. Take the geometric mean of the two bounds and
   use [$r^k\le F e^{-\eta d}$](ChargeLimit/TailDecay.lean).
   Summation retains part of the exponential in each prescribed
   lower bound on distance.

The estimates concern overlap coefficients before integrating over
fields. The [centered identity](CENTERED.md) also contains fermion
insertions and a signed vacuum normalization. These require separate
control even at arbitrarily large separation.

The [cross-term estimates](CROSS.md) implement this additional
step for the original normalization at finite volume.
