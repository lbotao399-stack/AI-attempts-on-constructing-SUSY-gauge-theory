# A uniform radius for the central current and pair series

## Paths and closed contractions

Use the counting fields of [the central rows](free.md). A
smeared current vertex is a sum of $Y(x)\psi(x)$ with the
given test and a fixed spin and color tensor. A bilinear is
a sum of $\psi(x)\psi(x)$ with its ordered indices. Use all
invariant color tensors. At this stage use linear curvature,
including the average over the clover leaves. Shift the
curvature ends of its contractions to the actual offsets.
The nonlinear correction is estimated under the original
measure. A raw spin pair may be centered by its stated
contact. Wick order a single vertex with the untwisted
nonzero-mode comparison at this same side and mass. In a
local parallel chart this is an invariant subtraction.
Use both orders of an exterior pair with their actual signs.

In products retain distinct square-zero source positions,
including when the profiles are identical. Take the sum of
absolute values of the coefficients multiplied by products
of their radii. Profiles have compact support $B$ and
$C^4$ norm at most one. For the moment take the sum of
radii on the two vertex families to be a small $r$.
Allow a fixed sum $R$ on the elementary rows in
[their norms](free.md) and on ordinary curvature smears.
Use actual ordered mixed and noise forms. A bare central
spin row of counting norm $c$ in $\psi$ units is an end
of cost $c$. An equation row contracts into the adjacent
ordinary or vertex slot by the signed $C^{-1}$ pairing
with the appropriate field factor. In particular
$a^{-1/2}\sqrt{a/2}=1/\sqrt2$. The equation self term
has already been removed. This leaves ordinary paths with
an endpoint vector of bounded norm. The same applies to
contact-restored mixed measured rows. There is no new
equation label at a noise birth.

First take the Gaussian curvature and nonzero spin modes.
With no self edges, every connected contraction of vertices
of valence at most two is a path or a cycle. For a path
on $v$ vertices use the two endpoint two-norms, the
operator bounds on $P,S$ localized at the supported
vertices and the norms of the multiplication maps. The
cost is at most $C_B^v$ times the two endpoint costs.
This includes a path with just two ends. For a cycle
with $j\ge5$ spin edges, apply the trace Hölder inequality
with five Schatten five-norms, the other factors in
operator norm. Its cost is at most $C_B^v$ by
[the frequency estimate](free.md). These bounds keep
the full contact on a curvature edge.

## The finite set of divergent cycles

There is at least one spin edge on every cycle. For
$1\le j\le4$ there are at most $2j$ vertices. A proper
connected subgraph is a path. The full degree of divergence is

$$
 3j+4(v-j)-4(v-1)=4-j .
$$

In the untwisted comparison subtract the Taylor polynomial
of the joint test in the relative arguments about a common
vertex through order $4-j$, with a fixed smooth radial cutoff
equal to one near that diagonal and supported inside a
common lift. Average the root over the vertices. Use
the cutoff on the sum of squared separations, so it is
invariant under permutations. The subtraction is a scalar
distribution supported at coincident positions. Compute its
coefficients by finite lattice sums and apply them only to
derivatives of the test at coincidence. Equivalently take
the forward Newton polynomial on relative lattice offsets
and average the axes and their signs. In the following use
ordinary Taylor jets of the smooth physical tests. Both
versions have the same limiting extension since their
remainders satisfy the same scaled bound and their jets
converge on each fixed shell. A self contraction was already
removed by Wick order.

Implement this rule **before** evaluating the true integral
by summing over disjoint collections of closed contractions.
For each selected cycle include minus its numerical Taylor
part, with its specified ordered matching sign, delete its
vertices and leave all remaining fields in their original
order. Apply this to the product with the individual Wick
subtractions. Every closed contraction uses every leg of
its vertices, so no additional pairing inside one selected
set is possible. For the reference law a fixed complete
graph therefore gets exactly the product of its subtracted
cycle values and its paths. There is no counterterm on a
path. Different vertices at an identical site still retain
their source labels. In other twists use exactly these
reference constants. On a short chart one changed kernel
in a cycle is smooth by [the image estimate](free.md).
It is trace class after smooth localization, uniformly on
the lattice, by the Fourier argument below at a fixed
length. Its cost with all remaining edges is bounded
by the product inequality. The difference of a one-vertex
Wick contraction has the same bound. This verifies the
subtraction also when a comparison twist has a spin zero.

Here is a shell proof at the full diagonal which does not
replace the projector $P$ by its absolute position kernel.
Take a smooth partition of relative diameters into dyadic
scales $s$ above the spacing, with a final cell at $s$
between $a$ and $2a$. One may use the Euclidean norm of
all pairwise differences. Away from the last cell one
edge has length at least $c_v s$ by a walk along the
cycle. Partition smoothly among such edges. For the
finite clover offsets include a fixed larger number of
finest shells in the last-cell estimate if needed.
Localize the root in cubes of side $s$ with bounded
overlap. There are at most $C_B s^{-4}$ such cubes for
$s\le1$, and all vertices lie in a bounded enlargement.
All degree-independent constants in this paragraph are
for $v\le8$.

On each cube the shell factors, excluding the test, are
smooth functions in scaled coordinates with bounded derivatives
of every fixed order. Insert cutoffs on the enlarged cubes
and expand in Fourier series. The absolute coefficient sum
is bounded by integrating by parts more than $4v$ times.
Each term gives one multiplier of norm at most one per
vertex, apart from the coefficient. For the long edge of
weight $w$, the localized counting matrix has trace norm
at most $C s^{4-w}$. Indeed divide the physical kernel
by $s^{-w}$ in the two scaled variables, cutting it off
away from the diagonal. The position estimates of free
give bounded scaled differences of every fixed order.
Expand on a discrete cube with period a fixed multiple of
$s/a$, rounded up with a fixed buffer. The absolute sum
of the two-variable Fourier coefficients is bounded by
summing $(1+|k|)^{-10}$ in eight dimensions, by ten discrete
summations by parts. A rank-one Fourier matrix costs at
most $C(s/a)^4$. Multiplying back by $a^4s^{-w}$ proves
the trace bound. At the last cell the bounded matrix size
and single-entry bound suffice. The **other** spin edges
localized to these cubes have operator norm at most $Cs$,
by summing $C a^4/(|x|+a)^3$ in each direction. The
curvature edges have operator norm bounded independently
of $s$ by restriction of the full projection. Thus the
cycle before Taylor gain costs at most $C s^j$ per cube,
whether the distinguished edge is a curvature or a spin.

For product tests the Taylor remainder has a sum of
separated products of suprema bounded by $C s^{5-j}$.
To check this without taking more test derivatives, expand
each factor and each of its derivatives occurring in the
root jet about the **same cube center** through total
order $4-j$. Scalar Taylor bounds on the errors cost
$s^{5-j-l}$ for a derivative of order $l$, accompanied
by $l$ relative powers. Expand the relative monomials into
differences from the cube center. All products through
degree $4-j$ cancel by exact polynomial reproduction.
Every remaining term separates with the asserted gain,
including terms depending only on the root. The cutoff is
one on these small shells. On shells above this fixed
size use the same bounds without a small-scale gain. This
proves a total cost per small shell at most

$$
 C_B s^{-4}s^j s^{5-j}=C_B s .
$$

The tail below $s_*$ costs at most $2 C_B s_*$.
For convergence on a fixed shell the long matrix converges
in trace norm by the same Fourier tail estimate. Each
other localized kernel converges strongly on two-norm
tests by its Fourier limit, first for smooth tests and
then by uniform boundedness. Thus the trace converges.
Cycles with at least five spin edges use finite-frequency
truncation of five factors by the fifth-norm tails and
strong convergence of the others. At fixed physical
momentum radius the localized kernels converge with all
differences by mesh quadrature, hence also in trace norm
by the same cube expansion. This proves the two limits
in order. For paths use strong convergence and converging
ends. A compact joint test at any fixed degree follows
by Fourier expansion with summable derivative weights.

## Singular modes and the coefficient count

A zero momentum in a twisted spin direction has **four**
ordered real slots. Keep its finite integral with mass
matrix $m C$, never a normalized inverse. In units of the
untwisted empty toral spin factor, the nonzero determinant
cost is at most $C n^{2q_0}$ by [the quadrature](toral.md),
$q_0$ the number of such directions. In an orthonormal mode
coordinate the omitted part of a counting spin row of norm
one has coefficient at most $\sqrt{a/2}$. A term using
$k$ zero slots therefore costs at most
$$
 C n^{2q_0}m^{2q_0-k/2}a^{k/2}
     = C(mn)^{2q_0-k/2}D_0^{k/2}
              \quad(0\le k\le4q_0,\ k\ \mathrm{even}).
$$
Use the continuous value at $m=0$. Each such slot at a
vertex is an extra normalized endpoint, with the same
$\sqrt{a/2}$ factored out. For equation contacts terminating
on these slots one can first apply the complete polynomial
equation at positive mass and then take zero. At positive
mass completing a full equation uses also the spin origin.
Consequently one must use the full delta, before omitting
that origin on **unpaired** spin lines. The same reasoning
applies to any incident contact at a mixed vertex.
The constants here may depend on the fixed period in a
sector with $q_0>0$. Such sectors have $r_A<r$ in the rank
notation of toral and are suppressed before the volume
limit. At $q_0=0$ the determinant comparison and all path
and cycle bounds are uniform on growing periods.

For the empty, one- and two-ended connected contractions, an
ordered path through a fixed set of $v$ bivalent positions
has at most $2^v v!$ choices before orientation and fixed
endpoint factors. This also bounds oriented cycles up to a
fixed multiple. The sum on distinct labels with product of
radii is at most $r^v/v!$. The same exponential estimate
holds after summing tensor entries in a fixed basis. The
elementary ends add at most $C(1+R)^2$ per connected sum.
An exponential of these connected bounds pays for disjoint
components by the factorial of their number. The at most
$4q_0$ distinguished ends give a fixed polynomial in the
number of available positions, absorbed by going to a
slightly larger radius before estimating. Thus for small
positive $r$ and arbitrary fixed $R$ the absolute series
converges uniformly at fixed physical period. At twice
a chosen smaller radius the same proof gives a tail
$C_{B,R}2^{-l}$ above degree $l$, doubling the elementary
radii as well. At this stage the proof is for the Gaussian
comparison. [The compact integral](free_measure.md)
proves the passage with the actual link tests.
