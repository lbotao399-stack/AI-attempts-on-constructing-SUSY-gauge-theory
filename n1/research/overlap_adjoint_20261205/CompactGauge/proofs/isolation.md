# Separating the measured simple factors at a cut

## Two independent sets of fine links

Fix the period and the positive margin $\delta$ between
either set of reads and the two link planes of
[the cut](cut.md). Use physical units. Use the
original variables $a=a_N$, $y=x_N$ and moving stop
$t$ of [the graph comparison](graph.md).
We will integrate the **measured simple** coefficients
on each side at fixed values of the other arguments.
The two sides in this last integration may use
independent samples, with a common sample for **all**
occurrences inside one side. This requires a further
estimate. The product with $\gamma_t$ in the graph
comparison alone does not prove such independence.

For the new samples take the positive **physical**
untwisted vacuum probability on the simply connected
product at period $D_0$, with all four spin cuts, and
with its nonnegative Pfaffian. Its integral on a
gauge test is exactly the empty component of
$d\rho_t$ of [the variation estimate](variation.md)
on that reference. No normalized nonempty spin
coefficient occurs in the probability.

Independently for each half divide the periodic vertex
set into cubes of side $n/4$ sites, $n=D_0/a$.
Use a uniform integer offset modulo that side in each
axis. Intersect with the open half, taking separate
connected pieces. On each resulting box draw one
independent copy of the reference and restrict its
links to the internal edges. Use the **original site
positions** modulo the reference periods. Bring these
links into the indicated parallel frame, translating
by a primitive to represent the given central
correction in that box. Use independent probability
Haar on bonds between boxes. Only the marginal on the
requested arguments is taken. A box can be lifted
even across a spatial seam. A different primitive
acts by a vertex center gauge on its edges and is
absorbed by Haar on outgoing edges. Changing the
parallel frame conjugates or permutes the equal
reference laws. This follows for diagram actions
from the actual action and the paired orientation.
In particular this probability is invariant under
independent connected rotations at **all** vertices.
For a change of edge lifts by a central cochain,
the probability with the new corrections is the
pushforward by that very edge change, by changing
the primitives inversely. It needs no information on
the other half or the temporal gluing.

Use the reflected construction on the other side.
In fact the untwisted probability is invariant under
a translated reflection by [the finite identities](block.md).
Reflection carries the uniform offsets to uniform
offsets and assigns the inverse of the same edge on
reversal. In particular a short loop inside a box
has its full finite reference distribution. Assigning
a fresh Haar matrix to such a loop would not give
this construction.

## Locality of a numerical emission

Take one product of the short matrix entries of
[the network estimate](network.md), including the
average off the $t$ sites. It has at most
$C(1+k_0)$ groups of diameter and total length
$C h_*$ in fine units, $k_0=\lfloor(\log y)^{1/6}\rfloor$,
$h_*=\lceil y(\log y)^{3/2}\rceil$. Coincident reads
retain their order. The short groups may be on
either side. Take their exterior indices fixed,
with coefficients of unit vectors, as in that
estimate. Retain the dummy connections in their
supports.

Use the proof of the short estimate through the
level $u$ maximal with $H_u\le y^{1/20}$, with the
same small label radius there. Its scalar $c(F)$
for the product $F$ is obtained by exponentiating
the accumulated marked numbers, then extracting
the prescribed labels. The open vector error is
at most $C a^{1/3}$. For computing this number
stop **only the marked recursion** earlier, at
the least $v$ with $H_v\ge a^{-1/5}$. Then
$u<v<N$ and $H_v\le a^{-1/5} L_v$ eventually.
The marked nonconstant total at $v$ in the small
radius is at most $M_{v,N}^{-2/3}$. Each later
step, numbers included, gains $L^{-2/3}$ with
its actual ratio $L$ by the one-child estimate
without a child sum. Consequently the sum of
omitted numbers is at most
$C M_{v,N}^{-2/3}$. On exponentiating and extracting
$p$ labels at radius $\eta$ as in that proof
the error is at most

$$
 C\eta^{-p}M_{v,N}^{-2/3}
 \le C\exp(o(y))\, a^{8/15} L_v^{2/3}
 \le C a^{1/2}.
$$

We used $\log(1/a)$ linear in $y$ up to a fixed
constant. The absolute scalar in this estimate
is the exponential of **marked numbers only**.
One must not evaluate an extensive unmarked bound
at $v$.

Let $r=a^{1/20}$ in physical units. Discard, in
this computation of numbers down to $v$, connected
transfers that extend a marked support by more
than $r/(4N)$ in a single step, measuring from
an incident marked child. Count the joined read
with both ends, determining sets and the incoming
record, before extracting a number. The total
error in the coefficient is at most $C a$.
Here are details of the estimate.

At level $s\ge v$ each cover unit or enlarged
local window costs at most $C a_s b_s$ in diameter
up to the fixed order losses in [the winding
calculation](sectors.md). The same bound applies
to the shift of anchor on going to that level.
Since $b_s\le C H_s^{1/20}$, the ratio of the
distance cutoff to this length satisfies

$$
       \frac{r}{4N a_s b_s}
       \ge c\,a^{1/20-19/100}/N\ge a^{-1/8}
$$

after delay, including any fixed power of $1+y$.
If a connected read leaves that ball, a walk
through its overlapping pieces uses at least this
many cover units up to constants, or the path or
window uses the corresponding native length. This
also applies to a merger far from one child and
to a scalar with no outgoing site. Use the spare
cover and path rates of the short-network proof.
As for a winding read, a factor
$\exp(-c a^{-1/12})$ remains after converting
to a hit and paying the order losses. If an
unmarked input differs from the reference on a
smaller local chart, use its winding gain at that
level, at least as strong. The first bare
networks have physical diameter
$C(1+k_0)a h_*$ below the distance cutoff.
A differentiated transfer in these small radii
costs at most $(1+y)^C$ by distinguishing once
in the two geometric sums. Summed input already
counts all anchors. Even allowing the volume at
a distinguished step, the loss in the log over
all steps is bounded by
$C N\log(2+y)+C\log V+p\log(1/\eta)$, with
$V=n^4$, $N\le C(1+y)$. The discarded sum with
this loss is below $C a$. This argument can also
be applied by telescoping the first discrepancy
with a restricted list. The retained absolute
majorants only decrease under restriction. In
particular no smoothness of the restriction
predicate is needed.

Each connected number now stays within distance
$r/2$ of every one of its original components,
by following an incident branch at each step.
Only connected numbers occur before exponentiation.
On a contractible neighborhood the entire restricted
calculation is identical in the reference frame
by [the local identification](sectors.md),
including the rule that a charge projection is made
before the corresponding external occurrences.
If a network lies in several boxes with an $r$
margin at every incident point, no number joins two
boxes. All short chart computations agree with
those on the respective reference samples.
Exponentiation consequently gives the product of
the numbers for the boxes, with the original label
multiplicities. The gauge labels on these networks
are even. The comparisons work at fixed external
tensor indices in those same frames.


## Comparison with both sets of samples

The probability over offsets of failing the $r$
margin is bounded by $C_{D_0}(1+k_0)r$.
Indeed on each axis the forbidden offsets for
a connected group occupy at most
$C(1+r/a+(1+k_0)h_*)$ sites modulo $n/4$.
The half boundaries do not enter since $r<\delta/4$
eventually. On the other offsets take the empty
component of the short-vector comparison separately
in each box on its full untwisted reference.
Its empty unmarked integral in reference units is
one. Thus the scalar for each box differs from its
physical vacuum expectation by at most $C a^{1/3}$
including the two discarded costs. The latter
expectation has modulus at most one. Telescoping
the product costs at most
$C p a^{1/3}(1+C a^{1/3})^p$ for $p$ nonempty
boxes. All frame translations have norm one.

Write $\mathbb E_{\rm box}$ for the expectation
in the two independent samplings, including the
offsets. On a failed offset use the bound one on
each sampled component product and $K'_t$ on
the true open vector. With $\Pi_t$ denoting
retention of the auxiliary arguments, this gives

$$
 \|(\Pi_t)_*(F\rho_t)
   -\mathbb E_{\rm box}(F)(\Pi_t)_*\rho_t\|_{\rm TV}
 \le C K'_t(1+k_0)(a^{1/3}+a^{1/20}) \le C a^{1/25}.
$$

The same proof allows any fixed number of separated
sets. It concerns their actual short networks with
their rotations, before any arbitrary test of the
remaining long arguments.

For the full comparison in [the graph proof](graph.md)
the following details ensure that this substitution
is allowed.

1. For positive and reflected families use the exact
   reflected grid with the upper normal corner and
   every digit and tie choice reflected. The grid
   vertices at spacing $ah$ agree since
   $h\mid M_{t,N}$ and the doubled coordinate of
   the plane is a multiple of $a_t$. Cells, suffixes
   and added stubs can be completed on their own
   sides since $ah<3 y^{-4}$. On opposite sides
   there is no common site in the measured columns
   or their births. The actual and replaced mixed
   matrices are block diagonal between these two
   families. The bounds for paths, exceptional sets,
   private runs and incident contacts are unchanged
   on reflection. For a sum over the two sides use
   the triangle inequality on the root norms.
   A local pair, polar or normal column uses the
   reflected stencil, including its prescribed
   signs, before taking a numerical mean.
2. In applying the graph proof retain just its
   observed grid edges, completed cells and
   polygonal intervals in these interiors. Their
   number is bounded by the original count. Use
   [the long replacements](smoothing.md) first on
   the original vector and also on the two sampled
   distributions. In a sampled distribution a
   distinct interval using a bond between boxes
   is Haar conditional on the rest because this
   bond is independent. Use this fact only on a
   private run or a distinct axial piece with all
   its occurrences identified. Otherwise the
   interval lies in one box. Use the estimate on
   the **empty component** of its reference against
   arbitrary bounded tests of the other products
   there and on all other independent draws.
   This is uniform in the offsets. No derivative
   lands on the other products. The same segment
   count $\lceil32(C_1+100)(1+k)\rceil$ at degree
   $k\le k_0$ pays the polynomial counting
   $y^{C_1(1+k)}$, the number of long intervals
   and $e^{C A_t}$, with error at most $C y^{-30}$.
3. Solve for one Haar piece in each long observed
   interval. For a remaining short observation use
   the private off-grid endpoint as in the graph
   proof. Rotations are allowed there in **both**
   sampled and true laws. On the sampled side even
   endpoint rotations at retained sites would be
   allowed, but use only the same rotations off
   those sites. Thus after these changes the
   observed Borel arguments are independent Haar
   variables in the integral, while the connector
   entries still contain the short pieces. Apply
   the short comparison above to each product in
   the matrix expansion with these Haar values
   held fixed. The total logarithmic loss is
   $C(1+k_0)(1+\log y)^2+C A_t=o(y)$. The cost
   from $a^{1/25}$ therefore remains at most
   $C a^{1/30}$. Undo the long replacements on
   the sampled side **after** this estimate using
   the original bounded argument. The integrated
   fourth orbit bound for the tails is unchanged
   on the samples because their full site law is
   invariant. Thus we may use the same leading
   comparison with $\mathbb E_{\rm box}$ in place
   of $\gamma_t$ at the stated enlarged error.

The result holds also with the central arguments
kept fixed through the simple integration. Use
the same position samples and conditional free
two-norm as in [the full iteration](continuation.md).
The replacement to small-width means precedes
this construction. In particular no extra
measured stencils are added to the short list.
The cost for the true central return and the
integrated errors is unchanged. In the resulting
leading expression the products on opposite sides
use independent simple samples, **with all central
arguments still on their original law**. No
independence of the two free-field halves is
asserted.
