# Removing the extensive bound from a compact observation

## One budget in each tile

Work on the simple product with the [cut data](cut.md).
Keep the simple **untwisted** divisor throughout.
Take a compact box $B$ including all arguments of a
local history from fixed $s$ to zero. This includes
all endpoints, tags and their stencils. For choices
of a transition entering $s$ take its finer level
as the observation level. Include every coordinate
monomial on the specified centered rows in a fixed
basis order, at every one of these levels. For
a containing cube of side $h_B$ there are at most

$$
 4d\sum_{\substack{0\le l\le s\\\mathrm{retained\ levels}}}
                       \lceil 2+h_B/a_l\rceil^4
$$

coordinate slots. Antisymmetry covers repetitions
and all other orders. Use bounded Borel multipliers
of norm at most one on the joint gauge and tag
arguments, and the full list of the [current and
pair profiles](profiles.md) of unit $C^4$ norm
supported in $B$. Keep all counterterms. In the
variation sum take the supremum separately on each
coefficient. Use radii $\eta q_i$ on profile labels
with $q_i\ge0$ of sum at most one on the box.

Fix a power of three $b$ large enough that a tile of
side $b a_0$ contains the box with the [two margins](halves.md),
the pulled-back birth neighborhood and an additional
$a_0$ of separation from its faces. Place all faces on
level-zero link planes. For large $D_0=3^i$ the number
of tiles per axis is an even integer $n_0 D_0/b$.
Write $M=(n_0 D_0/b)^4$ for the number of tiles.
Then for every $l$,

$$
             V_l/M=(b H_l)^4 .
$$

Use an arbitrary set of filled tiles with disjoint
label names. Give **each** a fresh budget
$\sum q_i\le1$, a coordinate monomial and a bounded
joint multiplier. Allow all signed reflected copies,
with the transformed orientations and lifted spin
seams. The cost of a fixed orientation change is
absorbed in the choice of radius. For a component
with arbitrary gauge dependence average the full
word including its multiplier under independent
connected site gauges on that tile's enlarged
endpoints. The expectation is unchanged by
equivariance and each transformed slot has unit
row norm. The averaging can be done separately
on disjoint tiles. In a fixed contractible tile
all central changes of representatives just translate
arguments. The same is true of a diagram change
with the transported color basis. Thus for a test
of the link arguments in one representative its
translate in any other is still an allowed bounded
test. No invariance under arbitrary *independent*
changes on intersecting insertions is assumed.

## Absolute bound on the array

Take initial radii $r q_i/8$ after the fixed profile
conversion. First prove an exponential bound for
all filled tiles together. At level $l$ use radii
$r q_i H_l^{4(4-\Delta_i)/5}$ with the rooted
absolute estimate after evaluating the profiles.
Keep all original support records and one spare
cover unit. At fixed root and degree one the
column reads arguments in one cell. A bounded
number of tiles suffice, giving $C r H_l^{-9/100}$.
For degree two use the unevaluated proof for
two labels with one additional cover exponent.
Its estimate after inserting the weights is
$C r^2 q_i q_j H_l^{-2/25}$. For a nonzero entry
of cover $n$ at $o$ the two profile positions
have descendants at distance at most
$C(1+n)b_l a_l$ from $o$. A remaining cover
exponent therefore pays
$\exp[-c(R_i+R_j)]$ with $R_i$ the physical
distance to the corresponding tile. Indeed
$\sup_l b_l a_l<\infty$. Sum over tiles using
the square of the convergent four-dimensional
exponential sum, independent of $D_0$ also in
periodic distance. The diagonal numerical
coordinates occur multiplied by their common-site
columns and vanish for distinct tiles. Thus the
degree-two estimate holds with a fixed constant
per anchor.

At higher degrees use the [connected bound](collisions.md)
on the already evaluated entries. Slots, label
identities and assignment predicates are kept
until after the disjoint-target tests. All remaining
choices are bounded independently **at the incoming
root** by conversion to hits with spare cover.
Evaluation is multiplicative on disjoint labels.
No Taylor zero is used on a partial list after
deleting terms with zero evaluated profile.
The linear factor is at most $C_j L_{l+1}^{-1/5}$.
With $p_l\le P H_l^{1/100}$ the quadratic forcing
is at most $P K^2 r^2 H_l^{-7/100}$ using
the [radius induction](profiles.md). Thus by
taking $K$ large then $r$ small the total costs at
each anchor are at most $K r H_l^{-1/25}$, and
those for new numbers of degree at least two are
at most $C r^2 H_l^{-1/25}$.

On each individual tile sum the scalar remainder
by the original profile bound, giving
$C_B M r^2 H_l^{-21/25}$ over the tiles. Across
tiles the local subtraction vanishes. A nonzero
evaluated entry on two tiles has
$1\le C(1+n)^4 H_l^{-4(19/20)}$ by the fixed gap.
The physical radius change gains at least
$H_l^{-4/5}$ for two or more labels. Absorb the
polynomial by spare cover before summing all roots.
The cross-tile scalar therefore costs at most

$$
 C r^2 V_0 H_l^{4-4(19/20)-4/5-1/25}
                 =C r^2 V_0 H_l^{-16/25}.
$$

The degree-one scalar is removed in full.
On all cut sectors the [winding estimate](sectors.md)
applies to these evaluated majorants by
distinguishing an input in the same geometric
series. The difference of scalar emissions costs
at most $C V_l e^{-c(n_l/b_l)^{2/3}}$ at level
$l$ after summing propagated differences. On a
cross-tile entry also the reference subtraction
is zero. On each common local chart use the
physical reference subtraction itself, so no
corresponding sector retuning is required. The
sum of these extra bounds is at most $C V_0$
since $n_l/b_l\ge c H_l^{19/20}$. This uses
only a finite set of local systems, including the
ones made by deleting directions.

Pending scalar subtractions below any fixed
observation level are needed in absolute value.
At each Taylor center only one tile can contribute.
Use the total individual-tile weight bound there
for its at most eight labels on a nonzero nonsingleton
subtraction. At degree one use the evaluated linear
bound. Their total cost below level $s$ is at most
$C(r+r^2)\sum_{l<s}V_l$. At the initial insertion
$t$ this gives the operator estimate $e^{C V_t}$
with **all** numbers pending, including the starting
preimages. The latter use one common-site list each.
In this calculation the insertion coefficient norms
are summed before applying a bounded test.

At fixed $s$ the remaining exponent and packing
cost at most $C K r V_s$ in the logarithm. Use
the scalar estimates above and [the vacuum
bound](vacuum.md) on the actual physical law.
The whole physical array costs at most $e^{C_s V_s}$
after its untwisted division. The later history
kernels have mass one. At common draws evaluate the
remaining coordinate slots by the alternating Gram
bound with row norms at most one. The bound holds
with the sum outside the supremum since the
positive majorants preceded gauge evaluation.
For the same insertion at $t$ on the comparison
law the total difference costs
$2^{-N/4}e^{C' A_t}$ by [the separate divisions](comparison.md).
The total number of additional coordinate slots
is at most $C_{B,s}M\le C_{B,s} V_t$. At each
fixed period make the error at most one by the
depth onset, independently of the label count.
This proves $e^{C'_s V_s}$ on the whole comparison
array, for all the allowed sectors.

## Repeated cuts with changing boundary data

Take an ordered coefficient on a single tile with
$k$ specified profile labels, each $q_i=1/k$ when
$k>0$. Divide it by $(8k/r)^k$ or by one if $k=0$.
Every array formed from disjoint reflected copies
and blanks has comparison value in absolute value
at most $e^{C'_s V_s}$ in the common reference
units by the array bound. This includes partially
erased twists. Translation by whole tiles and
reflection of faces respect the centered descendant
lattices. The reference numerical coefficients
are precisely those at the reflected sites by
[the order calculation](halves.md). No starting
subtraction joins distinct tiles.

At any cut through tile faces and the opposite
cut, apply [the unitary cut inequality](cut.md)
to the two half-products with their actual spin
order. If the two parities differ the value is zero.
Otherwise its absolute value is bounded by the
geometric mean of the two comparison values obtained
by retaining one half and reflecting it into the
other. In the children remove the holonomy and mixed
class of that direction. The positive reference
divisor is the same for both children. When changing
the placement of the cuts, transport every retained
tile by the corresponding frame, relift and spin
sign. The two interior integrals are unchanged
by the removal at the boundary, as verified for
the auxiliary draws in [the two margins](halves.md).
In the empty array the absolute value is at most
one by four applications of the cut with empty
insertions, even if some directions have never
yet been used.

At each comparison keep either half with probability
$1/2$. The filled count is a martingale in $[0,M]$,
since the retained count doubles. To make occupancy
constant in one direction use the circular list
of slab occupancy patterns, including all transverse
tiles. Cut before a longest run of equal patterns,
the second cut half a period away. Keeping the
half starting at that run, with probability $1/2$,
doubles its length or makes the entire list
constant. For a list of length $p$ a block of
$\lceil\log_2 p\rceil$ such choices suffices.
Thus the probability of nontermination after
$j$ blocks is at most
$(1-2^{-\lceil\log_2 p\rceil})^j$. Previous
constant directions remain constant on each
subsequent axis. Apply the rule on all four axes.
By bounded convergence the probability of ending
full from a single filled tile is $1/M$.

If the initial value is nonzero, both children at
every step have nonzero value. Apply the logarithmic
inequality for a finite trial count, stopping already
constant arrays. Bound the log by zero on the
empty arrays and by $C'_s V_s$ on full and unresolved
arrays. Let the trial count tend to infinity.
The initial log is at most
$C'_s V_s/M=C'_s(b H_s)^4$. No lower bound on the
random log was needed. Restoring the divisor for
the label weights and returning to the physical
reading **once** gives

$$
 \left|\frac{I_{\rm sector}(\text{one ordered tile})}
                    {\mathcal Z_{\rm ref}}\right|
   \le 2 e^{C'_s(b H_s)^4}(8k/r)^k .
$$

The same reasoning works for a complex Borel
multiplier of modulus at most one, hence for the
total variation of each local coefficient on
the joint auxiliary history. This estimate concerns
the lattice observation at the moving start $t$,
with prescribed counterterms and any of the
stated unit coordinate monomials.

## Sum over the labels and change the start

The sum over label subsets of size $k$ of the
products of the $q_i$ is at most $1/k!$ by the
total budget on this one tile. Since $k^k/k!\le e^k$,
taking $\eta\le r/(16 e)$ makes the sum over degrees
bounded by $2$ times the constant in the last bound.
This argument permits the variation supremum
separately on each coefficient. Sum over the
finitely many coordinate monomials. At fixed
levels and compact support a unit row expands
with cost at most the square root of the coordinate
count, with its specified physical normalization.
For any fixed total radius on these extra rows the
additional subset sum is bounded by the exponential
of this cost times that radius.

Let $F_T$ denote this local coefficient measure in
untwisted units with profiles from $T=N$ or $t$.
At fixed period compare the two starts at the
finest observing level $s$ by [the profile difference](profiles.md)
with [the winding transfer](sectors.md). Use the
same pending lower scalar factors on their specified
lists. For their differences apply the linear
scalar estimate on the changed singleton and
the changed total Taylor bounds on the other
entries, at just the finitely many levels $l<s$.
The fixed root counts cost at most $C_{B,s,D_0}$.
In a product telescope one distinguished change
with its summed estimate, then use positive
majorants on all other entries. This yields the
difference with the sum still outside the
supremum. As in [the graph proof](graph.md)
the loss below $s_*$ in the twisted case has
logarithm $o(\log H_t)$, so one can keep the
exponent $1/30$ at this step before paying fixed
period constants. Thus after a common onset,

$$
 \max(\|F_N\|_\eta,\|F_t\|_\eta)\le C_{B,s},\qquad
 \|F_N-F_t\|_\eta\le M_{s,t-1}^{-1/40}.
$$

The finitely many smaller selected periods use
their fixed-period bounds with an increased
constant. All higher-degree tails at half radii
gain $2^{-k}$ from degree $k$ onward. There is
no volume factor on the right. The estimate
holds in every simple sector **before** applying
a common component projection and without
division by any individual twisted vacuum.
