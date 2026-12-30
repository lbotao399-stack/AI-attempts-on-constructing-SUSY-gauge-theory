# Local smooth comparison with the sharp action budget

This proof is local in scaled coordinates. Apply it on a
cube of side one, with a fixed larger buffer inside a cube
of side ten. We may translate the center with the sequence.
Use slightly smaller open cubes at successive steps to
avoid boundary issues. All discarded widths can be fixed
in advance.

## Comparison lemma

Under [(1) of the theorem](statement.md), for every
sequence of such patches with $h,e\to0$, pass to a
subsequence. Write $\mu$ for the weak local limit of the
cell measures $\mu_h$ of [Projection](projection.md).
There are smooth fundamental connections on the smaller
patches with the following properties.

* After measurable choices of frames their coordinate
  transports converge to the lattice transports in
  $L^1(du\,dv)$ on the patch.
* The upper limit of their action on the patch is at most
  $(10/9)A$. More locally, on a compact set $K$ their
  upper limiting action is at most $(10/9)\mu(K)$.
  Equivalently for our use, if a region with a fixed open
  buffer has small $\mu_h$-mass, the region inside that
  buffer has correspondingly small comparison action.

Only a bounded patch is involved. These connections do
not need to agree on overlaps. The claim concerns
averaged transports, allowing the original lattice to
have arbitrary plaquettes in the $b$ term.

## 1. Compactness of line transports

The bound $h^2\sum r_p\le C$ follows from (1) and
Cauchy–Schwarz. In a fixed enlarged cube choose a lattice
root $z$ and use the axis paths from it in a fixed order
as site gauges. Some root gives

$$
 h^3\sum_e\|1-U_e\|\le C . \tag{4}
$$

Indeed average the left side over uniform roots.
For an edge from a uniform vertex, comparison of the
two axial paths amounts to commuting that one edge
through a bounded number of straight segments. In
each ribbon three coordinates of a charged plaquette
are determined by coordinates of the vertex or root,
and the fourth ranges over an interval. The probability
of charging a given plaquette is at most $C h^3$.
There are $O(h^{-4})$ edges. The resulting expected
left side is bounded by $C h^2\sum r_p$. The cube
is in a single lift throughout.

Let $L^h_i(x,t)$ be the transport on the line from
$x+t e_i$ to $x$, using the cells of the two points.
Work with signed lengths, with endpoints in a fixed
interior cube. For a fixed length, translating the
starting point transversely by one mesh step changes
the transport in $L^1(dx)$ by at most $Ch$. There
are two endpoint links, controlled by (4), and a
ribbon. Each face is used for at most $C/h$ starting
vertices, giving $Ch^3\sum r_p\le Ch$ for the ribbon.
A longitudinal shift uses just the endpoints. Rounding
a length uses one of two adjacent integer step counts.
Thus on any compact subdomain of the endpoint constraints,

$$
 \begin{aligned}
 \int\|L_i^h(x+y,t)-L_i^h(x,t)\|\,dx&\le C(|y|+h),\\
 \int\|L_i^h(x,t')-L_i^h(x,t)\|\,dx&\le C(|t'-t|+h).
 \end{aligned}\tag{5}
$$

For the first bound telescope integer translates.
For a remaining fractional shift each endpoint vertex
changes by at most one in each direction. The same
endpoint and one-ribbon estimates apply after summing
the bounded number of cases. The second bound follows
by summing endpoint links. All bounds use the same
enlarged cube.

By the $L^1$ translation compactness criterion and
diagonal extraction, the transports converge strongly
for every rational fixed length. The estimates (5)
extend the convergence to every fixed length, uniformly
in length on compact interior ranges, to a family
$L_i(x,t)$ continuous in $t$ with values in local $L^1_x$.
Use measurable representatives, with the a.e. class at
each fixed length given by this continuous family.
One construction takes spatial ball averages at each
length and their pointwise differentiation limits.
The values lie in $SU(2)$ almost everywhere.
Reversal and concatenation hold a.e. in $x$ for
each fixed tuple of lengths. This follows by passing
the exact line identities to the limit. The same
convergence holds for coordinate polygons with any
fixed displacement vector and fixed order. Use (5)
and telescope the bounded number of factors. Write
$T(x,x+d)$ for this limit. Integrating in $d$ gives
strong convergence for pairs of points. The choice
of reverse order in the definition of $T$ is harmless
since only finitely many orders occur.

## 2. The curvature bound survives with coefficient one

Pass to a weak $L^2$ limit $g_I$ of the nonnegative
functions $h^{-2} a_{v,I}$ on the cells. Local lower
semicontinuity against nonnegative continuous tests gives

$$
 \frac12\sum_I g_I^2\,dx\le\mu .
$$

The corresponding functions $h^{-2} b_{v,I}$ tend
strongly to zero in $L^1$. For a square in directions
$i,j$ with fixed positive side length $l$, the limiting
line transports obey

$$
 \|1-\operatorname{Hol}_I(x,l)\|
 \le \int_0^l\!\!\int_0^l g_I(x+s e_i+t e_j)\,ds\,dt
 \quad\text{for a.e. }x.                              \tag{6}
$$

To see the coefficient, first use $k=\lfloor l/h\rfloor$
full steps on each edge. The lattice chord is at most
the sum over the $k^2$ faces by unitary telescoping.
Test in $x$ with a nonnegative compactly supported smooth
function $\varphi$. The contribution of $a$ to the
integral is the pairing of the cell field $h^{-2}a$
with

$$
 h^2\sum_{s,t=0}^{k-1}\varphi(\,\cdot-sh e_i-th e_j).
$$

This converges uniformly to the square integral of the
translated test. The $b$ contribution vanishes by its
$L^1$ bound. The left side converges in $L^1$ by (5),
including the harmless endpoint adjustment from $kh$ to
$l$. This proves (6) by testing. In particular there is
no dimensional loss in the square estimate and no need
for linewise traces of a weak $L^2$ connection form.

## 3. Sampling the limit and returning to smooth connections

Take a new mesh $l\downarrow0$, independent of $h$, with
one common shift uniformly distributed over $[0,l)^4$.
On its edges sample $L_i(x,l)$. The line identities
and (6) hold simultaneously on this finite mesh for
almost all shifts. In particular the chord $d_{v,I}$
on a sampled plaquette satisfies

$$
 d_{v,I}^2\le l^2\int_{[0,l]^2}
             g_I(v+s e_i+t e_j)^2\,ds\,dt .             \tag{7}
$$

For a continuous nonnegative test $\psi$ supported in
the buffered patch, sum (7) against $\psi(v)$. We may
move the test into the integrand at cost bounded by
its modulus of continuity times the same sum with test
one. For fixed values of the two transverse coordinates
the square integrals now tile a whole plane in the
directions $i,j$. Thus the resulting upper bound is a
shifted Riemann sum in the other two coordinates for
the $L^1$ marginal of $\psi g_I^2$.

Shifted Riemann sums of an integrable function of compact
support converge **in mean over the shift** to its integral.
For continuous functions use uniform continuity. The mean
of the sum of absolute errors of approximation by a
continuous function is exactly the $L^1$ error. This
also controls the error for moving the test above.
It follows that along suitable shifts the sampled
Wilson measures $\frac12\sum_{v,I}d_{v,I}^2\delta_v$
have every interior weak limit bounded by
$\frac12\sum_I g_I^2\,dx$. Use a finite growing family
from a countable dense set of nonnegative tests, including
a majorant on the smaller patch. The same estimates give
a uniform total bound there.

The maximum sampled chord tends to zero in probability
on a smaller patch. Truncate $g_I$ at a fixed $M$ in
(6). Its bounded part costs at most $M l^2$ on each face.
By (7) the expected sum of the squared tail contributions
is at most the $L^2$ tail squared in the buffer. Send
$M$ to infinity after taking the upper limit in the mesh.
Thus the shifts giving the measure bound can also have
vanishing maximum chord.

Apply the [four successive cubical extensions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/cubical_index_action.md)
on the sampled mesh. That construction is cellwise,
restricts to the original transports at the edges and
only uses the small plaquette cap for the local action
estimate. In particular a patch with an extra layer of
cells suffices. Its output is a smooth fundamental
connection. Its action on a cell is at most $10/9$
times one quarter the sum of the Wilson energies of
the 24 incident squares, and

$$
 l^2\sup_{\text{cell}}|F|\le C\max_{\text{incident faces}}d .
 \tag{8}
$$

The last bound follows from the same finite extension
estimates with the maximum over that cell, or directly
by smooth dependence in a corner tree gauge at the
identity. Each face appears four times. The test-function
estimate and the vanishing diameter of these cells
give the asserted localized action bound. For a compact
set use continuous majorants supported in arbitrarily
small neighborhoods. The total on our patch is bounded
using a majorant inside the larger patch.

## 4. Comparing the transports after sampling

There are two approximations to check.

**Sampling the endpoints.** For a fixed displacement $d$
and grid offset, let $v$ be the grid vertex below $x$ and
$v+d'$ the one below $x+d$. The sampled polygon between
vertices is the limiting polygon evaluated at $v,d'$ by
line concatenation. Use the order prescribed for the
original continuous pair throughout. Conditional on $x$
in the random shift computation, $u=x-v$ is uniform
in $[0,l)^4$, independent of $x$ in the joint integral,
and $d'$ depends only on $u,d$. With $\|d-d'\|\le2l$,
the limit version of (5) gives

$$
 \int\|T(x,x+d)-T(x-u,x-u+d')\|\,dx \le C l .
$$

This uses a fixed polygon order for each comparison,
also when a short component rounds to zero. Integration
over $u,d$ proves the desired averaged estimate. There
are only finitely many possible vertex displacements
per mesh on a bounded patch. This is why a.e. identities
at those fixed lengths suffice. The shifts in §3 can
also be selected to make this $L^1$ error tend to zero.

**Interpolating the edges.** Identify each smooth fiber
with its lower mesh vertex by a coordinate path inside
its cell. Compare a straight axis segment to the line
of mesh edges between the two lower vertices, with
these endpoint identifications. Moving the transverse
coordinates one at a time gives ribbons at distance
$O(l)$ from the segment, with boundedly many end
polygons of diameter $O(l)$. In each encountered cell
the total area is $O(l^2)$, counted with multiplicity.
This follows by subdividing each coordinate ribbon at
the grid planes. Bound the chord error there by (8)
and the rectangle inequality. For a uniformly integrated
pair of endpoints, a fixed cell is within $O(l)$ of a
given axis segment of the polygon with measure $O(l^3)$,
since its three transverse coordinates come from the
two endpoints. End polygons have the same or smaller
bound. With bounded face incidence, the integrated
error is at most

$$
 C l^3\sum_{v,I}d_{v,I}
 \le C l^3\big(O(l^{-4})\big)^{1/2}
              \left(\sum_{v,I}d_{v,I}^2\right)^{1/2}
 =O(l).
$$

This argument also applies to a cubical interpolation
of the **original** admitted field with bounded local
Wilson energy, using $l=h$ and no auxiliary sampling.

Combining the two approximations with §1 proves the
comparison lemma. All convergence arguments took place
on one patch with its own gauges. If uniform local
existence of a comparison with fixed slack in finitely
many buffered energy tests and a fixed positive tolerance
in transport distance failed, translate one failing
patch per example and apply the lemma. Moving centers
and radii in compact ranges with a uniform positive
buffer are allowed by passing to convergent subsequences.
No simultaneous subsequence over all patches of all tori
is being assumed.
