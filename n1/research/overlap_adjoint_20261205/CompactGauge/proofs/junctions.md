# Summing the measured comparison at common sites

## Exposed ends

Use [the assignment convention](assignment.md),
$D_*=\lceil y^6\rceil$ and the ternary $u$ there.
The degree and period are fixed. In this proof a polynomial
cost means $C(1+y)^C$. In particular $a^{-1}=M/a_0$
and $\log M=(y-x)/B_g$. We detail the changes to
[the assignment count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/assignments.md)
needed for the nonmonotone descent.

Work before ray reduction. Expand the scalar differences
and the corner tensors, keeping the internal matrix
multiplications intact. First fix the scalar pairs,
the high gauge sites and widths, and any already paired
clover sites. Leave a path in a scalar pair with a
local column on the unpaired path list, with the
corresponding terminal stencil. Include on this
list also each of the clovers still read literally.
Each path has a root and a terminal site. Read it
from the root even if its transpose occurs in
the product.

A root occurring only once must coincide with an
exposed vertex. These are the embedded $s_0$ sites,
ends of the fixed observations, including all $W$
grid corners, fixed anchors and corners, and the
ends in the scalar factors. For a corner tensor
include the ends of its auxiliary partial and full
edges. There are polynomially many. At a different
singleton root integrate the original independent
connected rotation. The physical factors and local
contractions are singlets, the terminal letter or
stencil is equivariant and through actions cancel.
The one free adjoint has zero mean since its fixed
vectors are the Lie center of a simple ideal.
For several coincident roots use the counting
two-norm on two weights and the supremum on the
rest. The estimate is uniform in the positions
of these roots. In particular the prescription
produces no factor counting all microscopic
vertices on a through product.

With error $C_A M^{-A}$ for arbitrary fixed $A$
a terminal must be within $C u$ in fine units
of its own root, an exposed vertex, or an end or
turn of **another** path, including the fixed
polygons and scalar paths. Use a large fixed $C$
on each short lift. For a local stencil at the
terminal retain just the path test. Other singlet
stencils and physical arguments do not supply
witness vertices. Here are the two verifications.

* On a monotone path with no such witness consider
  the last $D_*$ bonds. Any other through run sharing
  a bond continues beyond the terminal coordinate
  in that axial direction by at least $2D_*$.
  Subdivide the other collinear runs at their own
  ends. On the interval sharing the bond use the
  continuation, untouched by the given path, to
  integrate the **whole** other product by
  [the first length estimate](intervals.md). The
  draw is joint for all uses of that interval.
  This removes its dependence on the shared bonds.
  Repeat for all lines met in those last $D_*$
  bonds. A private monotone stretch remains so
  integration on it kills the given adjoint.
* A centered path with no witness has width
  greater than $u$. Its high prefix on the $u$
  grid ends at the lower corner $X$ of the cell
  of its terminal. Keep the actual low suffix.
  On each of the eight full edges at $X$ there
  is a private interval of length at least
  $c u$ relative to that suffix by
  [the vacant third](corners.md). Every other
  path sharing bonds in this star goes through
  the entire corresponding edge, since no other
  end or turn is near. Every high traversal of
  the given path uses full edges as well.
  Integrate those eight products with independent
  Haar, once per edge. Rotate the new variables at
  $X$, holding the low suffix and every other
  fine variable fixed. At each earlier visit the
  two actions cancel, also for an immediate
  reversal. Through observations and all other
  paths are unchanged. Only the **end of the
  high prefix** transforms. Its single adjoint
  integrates to zero. This argument works for
  a zero last digit and for arbitrarily many
  earlier visits to $X$. See the two
  [graph identities in Lean](../lean/Corner.lean).

In these comparisons avoid any bounded number
of small stencils on the private intervals when
estimating the errors. For gauge averages of
width below $u$ the stencil is an additional
bounded list of straight runs. If it meets the
neighborhood in question it can instead be
counted as a witness with its own ends and turns,
fixed before summing the path positions. Its
absolute total weight is polynomial. For the
site estimates below only the three genuinely
local types are left free. Their bounded stencils
do not require any new cuts in the main term.
All long comparison errors are taken before
this count. The total raw weight, the choices
of placements and the number of comparisons
are bounded by a fixed power of $M$. Increase
$A$ accordingly.

## A uniform estimate at fixed paths

Terms with a hit on a physical letter vanish as
in [the incidence formula](assignment.md). Keep
the assigned multiplications in far-left order.
Apply [the tensor reduction](rays.md) to active
rays, protecting the **occupied runs** of the
straight families, including the grid observations,
before any finer subdivision. Their count is
polynomial since each digit path has
$O(1+\log M)$ runs. Extra short arguments from
the reduction are at the required gap. The
projections have norm one and the fixed Borel
projection has bounded cost. Split axial lines
at collinear ends. A long interval without
other interior cuts is integrated with all
its occurrences by the first length estimate.
The following describes the short intervals
which can be left in this procedure.

1. Ends or turns of active extra routes, terminal
   sites, low parts with a mask, active ray
   pieces and small fluctuating stencils have
   a fixed positive gap from **every** physical
   argument. Any polynomial enlargement still
   has half that gap eventually. Interior ends
   newly cut out by such pieces are included.
   Cuts inside a low part may keep the entire
   containing cell. All unmasked low moments
   depend only on full exposed edges and their
   exterior partial products.
2. Away from those enlargements, a line off the
   $u$ grid of lines carries no through high
   digit run. A fixed off-grid axial observation
   has separated endpoints after subdivision into
   distinct fixed collinear intervals. It therefore
   has a private stretch unless a short part
   touches the first list. Nonaxial observations
   have already been treated by the ray estimate.
3. On grid lines the remaining cuts are at
   $u$ corners or at the bounded number of
   interior ends of fixed axial observations
   and the exterior partial products of
   [the low tensor](corners.md). Insert the
   common $P_v$ there. Away from list 1 the
   independent rotations at these interior
   vertices give independent $P_v$ once per
   vertex. Every full edge is unchanged.
   Equivalently, a cluster of short intervals
   there has at most one $u$ corner, because
   $u/D_*\to\infty$ and only a bounded number
   of interior cuts can occur away from list 1.
   Solve out the partial products starting at
   this corner, or at either free end in its
   absence. The remaining edges between
   corners have a long interval. High visits
   at the same corner need no elimination.

A low part in an unpaired or mismatched digit
path is covered by its terminal mask, including
when the entire path lies in one cell. A
same-rule low part in an actual sublist has
its own mask in (2) of [the low tensor](corners.md).
The unmasked $P_v$ outside such a tensor occur
at shared endpoints and are covered by step 3.
In the rotation argument bounded extra letter
stencils move with their colors, so singlet
insertions do not restrict a rotation. If a
variable local stencil happens to meet a
chosen long interval, move the private stretch
in the error estimate only. Thus the centers
of windows in the main term can be chosen
independently of the variable local sites.

The remaining short pieces are polynomially
many windows, each of polynomial diameter at
the gap. Use (1) of [the simultaneous cut](release.md)
and (3) of [the local sum](individual.md). With
$j$ assigned nonlocal multiplications and $l_O,l_E,l_C$
local ordinary, equation and centered sites this
gives, after their site weights but before the
other path weights,
$$
 C_\epsilon M^{\epsilon-5j/2-l_O/2-9l_E/17-2l_C}.                  \tag{1}
$$
Take a smaller loss at each use. Borel tests
on the integrated variables can stay inside
the same variation norm. Fixed products of
profiles and masks have uniformly bounded
seminorms at this $\rho$. The centered mask
of the local pair is used also on its
subtracted reference mean.

## Counting arrows

Keep an arrow from each terminal to a chosen
witness. Each frozen polygon has at most
$C a^{-1/4}$ turns. A variable ray has that
same bound. All other turn counts are polynomial.
Potential self arrows to the given root count
as fixed. Partition first by equalities of
roots and hold the root choices through the
count, summing their weights as above. The
number of widths per label is polynomial.
For scalar positions fixed before this count
the absolute site envelopes at fixed widths
sum to a polynomial. Indeed apply Schwarz on
each common matching site, using
$\sum_{\substack{v\\\mathrm{cell\ sites}}} h^{-4}=1$.
The shared birth multipliers sum to
$a(\min(h,h')-1)/2$. A paired clover site
uses $a^4$ and (2) of [the assignment](assignment.md)
costs at most a polynomial.

For an ordinary path at width $h$ the site
weight apart from its root weight is
$\sqrt a\,h^{-2}$. A path with an assigned
multiplication costs an extra $a^{-1}$ and
gains $M^{-5/2}$ in (1). A path with a scalar
local partner uses $a^2 h^{-2}$, by the
[original normalizations](births.md).
A ray has $h$ of order $a^{-1}$, a clover
has weight $a^2$, bounded by $C h^{-2}$.
Delete a vertex with no incoming arrow by
fixing its target. Its number of sites is
at most a polynomial times $\min(h^4,a^{-1/4})$.
The costs for an ordinary path, ordinary ray
and clover are therefore bounded, up to
polynomials, by
$$
   \sqrt a\,\min(h^2,a^{-1/4}h^{-2})\le a^{3/8},
                \qquad a^{9/4},\qquad a^{7/4}.
$$
For a remaining cycle of length $b\ge2$
order its widths increasingly and free the
smallest terminal. Count backwards from it.
Apart from the extra factors just described,
the cost is
$$
 h_1^4\prod_{i=1}^b h_i^{-2}
             =(h_1/h_2)^2\prod_{i=3}^b h_i^{-2}.
$$
An arrow into a ray costs at most $a^{-1/4}$,
paid out of that ray's factor at least
$a^{1/2}$ in the power count. Thus any cycle
with a fermion or a local partner gains at
least $a^{1/4}$. A pure clover cycle with
$b\ge3$ gains at least $a^2$. By (1) any
remaining local type gives a positive gain.
These gains absorb the arbitrarily small
loss in (1) and every polynomial. The only
unpaid literal vertices are reciprocal
clover pairs. A scalar ordinary fine half
pair also drops out by its extra factor $a$.

## Mismatches and the order of summation

First treat any nonidentical scalar ray.
Fix all other scalar sites. For reciprocal
clover pairs one may sum at fixed partner
offset, as justified below. A fixed other
ray, fixed polygon and any polynomial
list of lines are allowed in (2) of
[the ray proof](rays.md). The cost of
exceptions is at most a polynomial times
$a^{9/8}$ even for a variable digit partner.
Off this exception integrate one private
stretch to give zero. The comparison in
the table is zero as well.

Now there are only polynomially many other
straight runs, besides fixed polygons.
A fixed nonaxial polygon has a private
interval away from these lines by
[the graph proof](graph.md). Integrate its
whole observed product first, keeping all
uses of a subdivided edge together. In
the following estimates fix the independent
sites of the other scalar and clover pairs.
For a mismatch use the difference multiplied
by its common mask. If a centered width
$h<n^{4/5}$ occurs against a fixed positive
grid, $n=D_0/a$, the other weight is bounded
by $C a^2$ per site. Integrate the variable
root unless it is exposed, using the same
rotation as before, now including all other
fixed path ends. This leaves polynomially
many root choices and price $C a^2 h^2$
per root. The different-rule comparison
is zero. This small-width step concerns
no equal-rule contraction.

For two extra paths remove strips of
$3P+40u$ layers from the relevant cell
faces. Here $P=\lceil\beta_{\rm bare}^{14}\rceil$
so $P/u\to\infty$. Use the two effective
orders $1234,2314$ in
[the connector calculation](connectors.md).
After removing the equal tails, the last
differing corner coordinate either gives
the indicated straight connector exactly
or gives a single interval with a variable
transverse coordinate. Against a different
order the penultimate axis 1 run of length
$P$ in the second path has that property.
Delete coincidences of these lines with
the other polynomial list. The deleted
fraction is bounded by $C(1+y)^C a$.
Every unused interval here and below
has room for the first length estimate.

For a digit rule against another rule
use the disjoint triples at places
$n^{3/10}\le v\le n^{3/5}$ of the
same calculation. Keep the two adjacent
second-coordinate digits two and all four
middle digits two. At least $c\log n$
disjoint triples fit for $h\ge n^{4/5}$.
The selected first-axis traversal is
separated by its transverse residue from
the other rule at the same site, including
the two possible first-axis runs of the
six-run path. Coincidences with a prescribed
other line at that place cost at most
$3v/h$. The exceptional fraction is bounded by
$$
        (1-3^{-6})^{c\log n}+C(1+y)^C n^{-1/5}.
$$
Use the smaller cell when both widths are
fixed. In all these volume estimates with
a variable width use Schwarz with the
counting norm on that width and the bounded
weight of the fixed family on the exceptional
fraction of each cell. This loses at most
half the exponent. Away from the exclusions
the replacement is exact or the private
adjoint has zero mean. Use (1) on the
exceptional sets with a sufficiently small
loss. The estimates concern full site
assignments and use no cancellation between
different assignments.

## Reciprocal pairs

For clovers with reciprocal witness arrows,
all points of either route in its positive
cell are coordinatewise below its terminal.
Thus $|v-w|_\infty\le C u$ on the common
lift, since both coordinate inequalities
hold up to $C u$. The two positive widths
are at most $n/32$, so the opposite
inequalities cannot involve different
translates of a terminal. There are
polynomially many partner offsets as
used above. A cluster of $b\ge3$ such
nearby sites costs at most a polynomial
times $M^{4-2b}$. This covers also
overcounting of reciprocal matchings.

Fix the offsets. Delete the same boundary
strips and line coincidences as for extra
paths, including all other pairs. Their
cost is bounded by $C_\epsilon M^{-1+\epsilon}$
by (1). If the spatial sites differ use
a middle interval on the final time run.
The other final run lies on a different
line and the earlier time runs are shifted
by $P$ in the first coordinate. If only
time differs use the penultimate first-axis
run at time $v_4-P$. This time is different
from the other such time and from the
initial corner times. One adjoint has
zero mean in each case.

For equal sites use one common Haar interval
on the terminal run. In one simple sheet
the integral of the conjugates of a rank-one
operator commutes with the adjoint action.
Complexification is irreducible since the
complexified algebra is simple. Taking the
trace gives the actual scalar
$$
          F_{p_i}(v)\cdot F_{p_j}(v)/(d\,g_0^2)
$$
times the relative transport. Different
sheets with independent connected rotations
give zero. For the relative transport use
the last differing coordinate in $2314$
as above. This gives zero unless only the
second coordinate can differ, when it is
the stated straight connector. The scalar
minus its true mean is a type $C$ site
with weight $a^4$ and the retained mask,
so it costs $C_\epsilon M^{-2+\epsilon}$
after summing by (1). The other equal pairs
can be fixed first. The mean gives exactly
(2) of [the assignment](assignment.md),
with $d=8$ on the octet. Restore the
excluded strips with their previous bound.

For the common nonempty list $B$ in (3)
there and a resulting perfect pairing
$\gamma$ on it, the coefficient of its
product is now
$$
     \left(\prod_{i\in B}G_i\right)
     \sum_{\substack{\sigma\subseteq\gamma\\\mathrm{submatchings}}}
                  (-1)^{|\sigma|}=0 .
$$
The equality is at the **same** sites
before taking variation. With $B$ empty
all the perfect comparison pairings remain.

## Remaining low observations

After these reductions a small fluctuating
gauge stencil within a polynomial neighborhood
of an occupied line or low word costs at
most $C_\epsilon M^{-3+\epsilon}$. Indeed
the occupied length is at most $CM(1+y)^C$
and the site weight at most $C(1+y)^C a^4$.
Use (1) there. For any of the remaining
small gauge sites fix the other sites,
integrate long intervals off its stencil,
then use the centered sum at the end of
[the interval proof](intervals.md). If it
meets another small stencil, the neighborhood
count applies again. All the other absolute
envelopes sum to polynomials.

What remains consists of full grid products,
the nested words, the fixed observation
arguments and the tabulated comparisons.
Use [the joint corner integral](corners.md)
on each sublist of the moment inverse. This
integral works for products of polynomially
many high edges and for arbitrary tests of
the retained variables. At each nonempty
masked sublist the factor is the convolution
of the inverse with its own moment, hence
zero there. The empty one leaves the positive
comparison times the unmodified physical
coefficient. Restoring the same unmarked
moments on the comparison costs the same
error. Polynomials times $e^{-c y^{1/40}}$
are bounded by $C e^{-c' y^{1/40}}$ for
$0<c'<c$. This gives (5) of
[the assignment](assignment.md), with no
dependence on the test of the measured
arguments beyond its supremum norm.
