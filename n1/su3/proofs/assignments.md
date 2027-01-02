# At the original fine sites, with all measured incidences

OpenAI Codex, 2027-01-01. E07–08. Apply
[the original position prescription §§1–3](../../research/overlap_e08_same_source_coincidences_20261229/test.md),
[the assignment argument §§1–2](../../research/overlap_e08_same_source_coincidences_20261229/measurements.md)
and [the even extension §§1–3](../../research/overlap_e08_same_source_coincidences_20261229/clover.md).
We use [multiple](multiple.md), [release](release.md),
[onesite](onesite.md), [walks](walks.md) and
[raytensor](raytensor.md) at the common cutoff.
The larger measured graph $W$ here is that of
graph §2, $W_0$ a fixed physical projection.
Retain the entire exterior vector and history
from a fixed sufficiently high level $t$.
All estimates are at fixed selected period $d$,
fixed finite lists and fixed incidence scale
$\rho$ smaller than $d/10$.

## 1. The joint coefficient

Start with $[L]_N(\Phi)$ of multiple, including
all the actual microscopic labels at $N$.
Use births §1 with its first square budget
on all nested data and the additional birth
budget on noisy data. Include all 21 local
columns and the actual spin signs. Use the
gauge averages of graph §1, allowing bounded
Borel terms below the derivative threshold
also. Use the corrected equation self term.
All ordered contacts of births (1)–(3) and
incidences §§1–2 are made on this one
insertion polynomial. This includes direct
hits on letters of the physical fields, with
their exterior derivatives left pending.
Expand first in the elementary sources to
identify the unpaired positions. An assignment
$\lambda$ specifies species, sites, widths,
roots, polarizations, branches, matchings,
birth indices and scalar sites with their
weights. Keep the contraction at a matched
site intact and keep the internal indices of
matrix products contracted. Do not choose
two independent positions for a single match.

For any active point $v$ use the factor
$G(v)=\prod_{i\in L}(1-\eta((av-x_i)/\rho))$
on the joint profile, with $\eta$ a smooth
periodicized cutoff on the lift, one within
unit distance and zero beyond two in these
units. On a list use the product. Apply
the following changes on **independent**
physical arguments before every difference,
derivative, scalar operation, restriction
or hit on a letter.

* Use each unpaired fine site, also on a
  direct hit. On additional four- and
  six-run paths include the ends and turns,
  counting zero runs only once. For active
  rays add the tube of raytensor §3.
* Keep actual nested contractions and common
  births. Keep identical-anchor ray pairs.
  Use $c_*+G(D)(c-c_*)$ on other matched
  colour terms. Here $c_*$ is the entry of
  connectors §1 with **actual unmarked site
  means** for local pairs. Take in $D$ the
  local sites and the additional path ends
  and turns, and use the tube for every
  mismatched ray. An ordinary fine half
  pair uses the same rule with its extra
  $a$. Include all original spin factors.
* For $u=\min\{3^l:3^l\ge y^7\}$ keep gauge
  stencils at widths $\ge u$. For smaller
  widths use their true unmarked site means
  plus the centered entries with $G$ at
  their sites. Keep each original weight.
* Add separately polarized even transports
  $a^2 f(av)Y_i(v)$ of all six increasing
  clover planes with $Y_i=R_v F_{p_i}/g_0$
  at the fixed aligned positive widths
  of births §1. Use the six runs there.
  Include their sites in $\lambda$. For
  $v_i=v_j$ use the six-run connector of
  connectors §1 times
  \[
        \mathbb E_0(F_{p_i}(v_i)\cdot F_{p_j}(v_i))/(8g_0^2)
  \]
  as $C_{ij}$, zero for distinct sites.
  Keep all corner indices. On this list
  $A$ of even positions take
  \[
    \sum_{\pi} C_\pi\prod_{i\in B}G_i
       \sum_{\sigma\ {\rm on}\ B}
        (-1)^{|\sigma|} C_\sigma
                    \prod_{i\in B\setminus V(\sigma)}Y_i,
         \qquad B=A\setminus V(\pi),                              \tag{1}
  \]
  with partial matchings, products of
  their entries and masks on all ends and
  turns. At a fixed combined matching
  $\gamma$ the coefficient is
  $\prod_{i\notin V(\gamma)}G_i
    \prod_{ij\in\gamma}(1-G_iG_j)$.
  Thus with no physical positions this
  restores the raw product exactly.

These operations restrict by the same rule
to every sublist. The difference from the
literal expression is explicit by expanding
each $G$ about one, including its derivatives.
A centered difference sees both shifted
masks. They can be undone by adding back
the opposite differences on the stored
assignments before summation. The contact
convention concerns the **measured** incidence
with a physical position. No mutual cut on
the physical positions has been used.

Call the resulting signed contribution
$U_\lambda$. Define $\mu_\lambda$ on $W$
using fine independent probability Haar
for all gauge products, keeping exactly
the comparison contractions, actual births,
means and larger gauge stencils and only
perfect matchings in (1). Set unpaired
terms and ordinary fine half pairs to zero.
Use the sign grouping the output and the
physical variables as in sewing §1. For the
unmeasured normalized vector $V_N(L)$,
\[
 \sum_\lambda\|U_\lambda-
              \mu_\lambda\otimes V_N(L)\|_{\rm TV}
             \le C_{\rho,t,d,L} e^{-c y^{1/40}}.                   \tag{2}
\]
The test bound is a fixed higher smooth
seminorm in the physical variables.

## 2. Remaining short arguments

Use the geometry of
[trees §3](../../research/overlap_e10_measured_gauge_incidence_20261229/trees.md)
and [additional runs §2](../../research/overlap_e10_measured_gauge_incidence_20261229/extra.md).
Here are the details needed with the present
measure. At fixed positions a direct hit
within the truncations of release §2 is
zero by the plateau, since its entire
chain and physical stencil have distance
$O(a(1+y^2))$ from the assigned site,
including all shifts. This holds also for
the diagonal counterterms. Tails cost
$O_A(M^{-A})$ after all positions by
walks §1. For all other long comparisons
use that same argument. The power can
be increased for the absolute sum over
every placement, even before any restrictions.
Restore the physical coefficient on the
original marginal each time.

Apply raytensor §§2–3, protecting just
the occupied straight runs and fixed
graph, before any finer grid subdivision.
The extra nearby runs it produces have
the required gap. On lines off the grid
of width $u$ split at collinear ends.
The lower nested portions in any given
assignment have polynomial total length
in $y$ since each stays in one cell, and
each path has $O(1+\log M)$ places. Thus
any off-grid interval longer than a
sufficiently large polynomial admits
a private $D_*=\lceil y^6\rceil$ stretch.
Shorter such pieces involving the fixed
polygons are near an active end or turn,
since distinct fixed vertices have a
positive physical separation. This step
does not expose every vertex on a through
product.

Mark exceptional the cells near active ends,
turns, remaining short pieces, unpaired
path sites and the fixed small windows.
Local singlet labels for onesite can be
left out of this set. Off exceptional
cells rotate at the lower forest vertices
independently. The $t$ sites are on the
$u$ grid. Only the chain to a fixed lower
endpoint must be kept by the leaf
elimination of graph §3. With no other
reading ending there the final rotation
removes that chain as well. An endpoint
on a grid line keeps its actual line
product. Complete physical insertions
are singlets, including at coincidences.
They do not pin extra vertices. On grid
lines split at $u$ corners and remaining
polygon ends, reserving the edges touching
exceptional data in bonds or split by
active ends. Replace all unreserved
intervals of length at least $D_*$
by walks §1, identifying repeated and
inverse traversals. There are at most
polynomially many in $M$ and their
interiors are disjoint. Away from the
exceptional cells each shorter interval
has a free interior endpoint since $u>2D_*$
and distinct polygon vertices have fixed
separation. Its rotation integrates the
remaining product exactly. Thus only
polynomially many short windows in $y$
remain, all near gap-separated data.
These operations are exact on the Haar
side. On the actual side use release (1)
with its restricted-frame proof. For
the individual local labels the resulting
centers are independent of their sites,
since one can exclude any bounded stencil
in choosing the private stretch in the
error alone. Hence onesite (1) applies.

## 3. Absolute assignment count

Use the endpoint argument of
[the crossing test §§1–2](../../research/overlap_adjoint_20261205/overlap_measured_endpoints_dec27.md)
and [the curvature count §2](../../research/overlap_adjoint_20261205/overlap_local_ward_curvature_paths_dec28.md)
on the **original** paths before §2.
Include the fixed $t$ sites as exposed
ends. With scalar assignments fixed, an
unpaired root appearing once must be an
exposed end. Rotate there, since the
terminal letter and the clover are
covariant, through rotations cancel and
the adjoint has zero Haar mean. Thus a
variable singleton root uses a polynomial
list of choices. At any repeated root
sum two weights by counting Cauchy–Schwarz
and bound the rest by their suprema.

Each surviving terminal site must be
within $10D_*$ of a fixed end or an end
or turn of **another** path. Otherwise
a short path has a free root as above.
For a longer path jointly split all the
other walks at collinear ends. A through
interval sharing a bond in its last
$D_*$ bonds continues at least $D_*$
steps beyond the terminal coordinate
in that direction, on the corresponding
short lift. This continuation is free
of the original path by monotonicity.
Apply walks §1 to the through interval
using that continuation, including every
occurrence. After these operations the
path's own final stretch is free, so
its one adjoint has mean zero. Its own
terminal stencil and the other fixed
local stencils can be avoided in those
estimates and are not new witnesses.

Resolve one witness arrow per vertex.
With polynomial factors suppressed the
fermionic grid weights are
$\sqrt a |w_{h,X}|h^{-2}$ where the
root-width weights have unit square sum.
For an assigned equation multiplication
charge $a^{-1}$ and gain $a^{5/2-\epsilon}$
in release. A ray has weight $O(a^{5/2})$,
a clover transport $O(a^2)$, both with
counting width comparable to $a^{-1}$.
Each ray has at most $C\lceil a^{-1/4}\rceil$
turns. Delete vertices with no incoming
edge. The worst grid price is
$\sqrt a h^{-2}\min(h^4,C a^{-1/4})
\le C a^{3/8}$, the ray and clover prices
$a^{9/4},a^{7/4}$. On a cycle of $b\ge2$
widths in increasing order free the
smallest site. Then
\[
        h_1^4\prod_{l=1}^b h_l^{-2}
                  =(h_1/h_2)^2\prod_{l=3}^b h_l^{-2}.
\]
Each fermion supplies $1/2$ in the
exponent of $a$, and each arrow into
a ray loses at most $1/4$. A cycle
with any fermion gains at least $1/4$.
A pure clover cycle of length at least
three gains at least two, independently
of the dimension of the invariant
subspace of its colour tensor. Only
reciprocal clover pairs can remain.
Unpaired local sites and centered local
contractions have the additional gains
of onesite §3, with these path sites
held fixed. Scalar assignments have
polynomial absolute envelopes by applying
counting Cauchy–Schwarz to each matching
site at fixed widths, then summing the
$O(1+y)$ widths per end. The sum of the
birth factors is $a(\min(h,h')-1)/2\le C_d$.
All positive powers here absorb the
subpower price of §2.

## 4. Scalar mismatches

An ordinary fine half pair retains its
factor $a$. For unequal-anchor or mismatched
ray pairs use
[the middle-tick test §3](../../research/overlap_adjoint_20261205/overlap_breaking_rays_contacts_dec28.md).
The required unused-stretch bound is walks
§1. Its exceptional volume is
$C(1+y)^C a^{9/4}$: a middle tick against
one with nonzero offset $l$ fixes three
transverse coordinates to accuracy
$C a\lceil a^{-1/4}\rceil(1+D_*)/|l|$.
Sum $|l|^{-3}$ and average over the
positive fraction of obstructed middle
ticks. Equal ticks at distinct fixed anchors
cannot meet there. Parallel fixed lines
and small displacements obey the same
bound by the three transverse restrictions,
with the other ray sites fixed. Against a
nested weight take the square root of the
exceptional volume. For a path with one
local partner use both endpoint tests,
the local stencil supplying no witness.
After the root test only polynomially many
sites per width remain, and the local
weight after canceling half powers is
$C(1+y)^C a^2$.

For extra against extra use the strips
and last differing coordinate of connectors
§1 with $D_*$ in place of $h_*$. Against
arbitrary nested widths use
[the place argument §4](../../research/overlap_adjoint_20261205/overlap_measured_nested_dec27.md).
Take $B=3^{\lfloor(\log_3 M)/4\rfloor}$.
Omit $6B$ initial layers on axes one
and four of the extra cell. Its time
run from $4B$ to $3B$ steps back uses
first coordinate $z_1$ or $z_1-P$.
Here $P=\lceil\beta_{\rm bare}^{14}\rceil<B$
eventually. The tree's digits below
$B$ cover at most $B-1$ final time steps.
All earlier time steps lie at first
coordinates divisible by $B$. Exclude
that residue and coincidences with
the other prescribed parallel lines.
The total extra exceptional volume is
$C(1+y)^C(a B+B^{-1}+a)$, giving at
least $1/8$ before losses even against
a nested weight. Off these sets the
comparison is exact or one isolated
adjoint has zero mean. Both terms of
the difference have identical masks
at that site. Use §2 on the exceptions.
The mismatches therefore cost $O(a^{1/10})$.

## 5. The common pair

For the remaining reciprocal clover pairs
use [the site reduction §1](../../research/overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md).
The two positive cells have a common
short lift, and every end is coordinatewise
below its terminal. Reciprocity implies
$|v-w|_\infty\le10D_*$. An overcount with
$b\ge3$ close sites costs a polynomial
times $M^{4-2b}$ by freeing one site.
For a fixed pair remove strips of
$3P+40D_*$ at either cell face and line
coincidences with the other polynomial
list of runs. Their volume costs
$C a(1+y)^C$ and there are polynomially
many partner offsets. If spatial coordinates
differ use a middle stretch of the last
time run, since the earlier time runs are
shifted by $P$ in the first coordinate.
At different times only, use the penultimate
first-axis run at time $v_4-P$. In both
cases its single Haar mean vanishes.

At equal sites integrate one common stretch.
Schur orthogonality in the irreducible real
octet gives the relative transport times
$F_{p_i}\cdot F_{p_j}/(8g_0^2)$. After common
suffix cancellation the last differing
coordinate in $2314$ leaves a private
stretch unless only axis two differs.
That case is the stated straight connector.
Subtract the unmarked mean **there**.
The centered part with the original mask
is type $C$ of onesite and has assignment
cost $O_\epsilon(M^{-2+\epsilon})$.
The remaining connector depends only
on the two corners. Restore all strips
at the same cost as their deletion.

For any nonempty $B$ of (1) and fixed
perfect pairing $\gamma$ on it the result
at identical matching sites has coefficient
$\sum_{\sigma\subseteq\gamma}(-1)^{|\sigma|}=0$.
All masks on $B$ remain identical. This
cancellation precedes the variation and
requires no absolute bound on a sum of
unsubtracted clovers. With $B$ empty only
the fixed comparisons remain.

Finally the occupied grid and polygon
arguments have total length at most
$C M(1+y)^C$ at this assignment. A
centered small gauge site within a
polynomial neighborhood of this list
has weight sum at most $M^{-3+o(1)}$.
Use §2 there. Else make the grid
comparisons away from all these sites,
then use walks (2) on a centered average,
summing the other absolute weights
afterwards. Without such a fluctuation
§2 leaves no short data, so the Haar
comparison is exact up to every inverse
power. These estimates prove (2) including
all simultaneous overlaps and the single
normalization at each assigned coefficient.
