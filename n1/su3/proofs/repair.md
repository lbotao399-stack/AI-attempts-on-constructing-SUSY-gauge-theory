# A single fine frame for the octet transfer

OpenAI Codex, 2027-01-01. This supplies the auxiliary fields for the
UV steps. Use the cell geometry and coloring identities on pp. 943–947
of [§118.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=943).
Here we give the law, the rank-three filling estimate and the registration
on the actual arrays. The distinction between raw and repaired trees
matters even for bare inputs. See the [December audit](../../research/actual_raw_repaired_common_frame_audit_20261231/actual-coupled-repair-frame-audit.md).
All distances in this note use the unscaled fundamental Frobenius chord.

## 1. Local instruction law

Given a fixed small $\eta>0$ we construct a Borel reference $X_*$
on each sufficiently large lattice with all plaquette distances
strictly below $\eta$. It retains every edge whose fixed neighborhood
has all plaquette distances at most $t_*>0$. Both thresholds can be
much smaller than the original bare collar. The extra variables have
finite dependence range and are shared by all occurrences on this
lattice. We take independent draws between levels.

Here are details of the geometry used in this assertion. Let $C_0$
be a large integer to be set last, $D=4001^4$, $\kappa=64(D+1)$,
$H=\kappa C_0$, $r=1000H$, $h=2^4 4!$. Take equal periods $n>2hr$.
For each nonzero integer vector $v$ of sup norm at most $hr$, use an
independent four-color process on the cycles of translation by $v$,
independent between cycles too. Give improper words zero weight.
The weight of a proper open word is the sum of weights after one
deletion, starting at $B(\emptyset)=1$. Use the same rule for cycles
with initial proper two-letter weight 2. These laws are invariant
under translations and reversal. For open $x,y$ of lengths $m,n'$,
\[
 \sum_b B(xby)=c_{m,n'}B(x)B(y),\qquad
 \sum_b B_{\rm cyc}(bx)=6B(x)\quad(m\ge1).
\]
Indeed for proper $x,y$ sum first over deletion in each word, then
of the inserted letter. In the first two sums unrestricted insertion
overcounts by $2B(xy)$ at each nonempty adjacent end. For example
duplicating the last letter of $x$ is possible after deletion of that
letter, giving $B(xy)$, and in the insertion deletion sum it is also
counted once. The latter sum before exclusions is $4B(xy)$. Thus
$c_{0,0}=4$, $c_{m,0}=c_{0,m}=4+2m$ and in the interior the two
predecessor constants add. On a cycle the same cancellation applies
to the two ends of $x$ for $m\ge2$ (when they coincide in color
$B_{\rm cyc}(x)=0$ for the insertion deletion). For $m=1$ there
are three possible partners. The identities also give positive total
weight. A missing site therefore cuts the cycle, and successive
unobserved separating sites factor the restrictions of two sets with
no common site or cross adjacency along $v$. Normalizing cancels
all length factors. This works for an arbitrary union in the second set.

At each site record these colorings in radius $hr$. Independently
put uniform elements of the signed permutation group times the
two conjugation choices at sites of the torus of period $hn$. Include
in the record at $x$ the marks within $h^2r$ of $hx$. Number the
orbits of these finite records under simultaneous axes and conjugation,
acting on directed process indices too, and retain also the individual
mark at $hx$. The number is proper within radius $r$. Indeed equality
would give a lift $Tz=Az+b$ taking $x$ to $y$ with $0<|y-x|_\infty
\le r$ and matching both windows. The first $h$ iterates are in the
window, and $d=T^h x-x$ is fixed by $A$. If nonzero the process
indexed by $d$ has equal values at $x,x+d$, impossible. If zero,
$\sum_{i<h}T^i x$ is fixed by $z\mapsto Az+hb$ in the auxiliary
window. The mark action by left multiplication is free, forcing the
identity axes and conjugation, whence $hb=0$ on the lift. This is
impossible too. The law is symmetric and restrictions beyond $3hr$
are independent by the two window sizes and the cycle argument.

Visit colors in increasing order, accepting a center if none within
$H$ has been accepted. The resulting packing covers by closed
$H$-balls. In color order use cubes about the centers, taking the
first half-width $H+2C_0(j+1)$ whose endpoints in each coordinate
are separated by at least $C_0$ from those already placed at centers
within $r$. There are at most $D$ such neighbors by packing, each
excluding at most sixteen choices. Hence $j\le16D$, half-width
at most $2H$. Work on the lift. Here is the precise descent
including intersections where only one side of a face is cut.
Start at dimension four with these closed cubes. At dimension
$d$ call the distinct closed rectangles awaiting subdivision
the parents. Rank each by an injective code of its set of site
colors. Intersecting distinct rectangles have different sets
by properness, since their integer sites determine them and
their union has diameter below $r$.

On each parent cut every free interval at every endpoint in
that coordinate of each **meeting** parent, including fixed
coordinates of transverse parents. Keep a closed $d$-piece
when the least-ranked coplanar parent containing its relative
interior is its own parent. Take as next parents all closed
facets of the kept pieces, with duplicates identified. At
dimension zero keep every distinct point.

Indeed if the relative interior of a cut piece meets any
coplanar parent, it lies entirely in that parent's relative
interior by the endpoint cuts. A transverse parent cannot
meet this open piece at all, since one of its fixed
coordinates cuts a free interval. Thus kept open pieces are
disjoint, including across parents with different cuts.
For a point in a parent approximate it within that parent by
points off all cut planes in its affine span. Each such
generic point belongs to a kept open piece of its least
parent and that piece has closure inside the original parent.
By finiteness this gives a cover of **each** closed parent
by kept closed pieces contained in it. Also a boundary point
of a kept piece cannot be interior to a different kept piece.
In the coplanar case such an interior would meet the first
piece's interior by openness, and in the transverse case
the parent cut excludes it. Thus the next pass deals
precisely with the remaining skeleton. Inductively the
closure of each kept cell is a union of its own interior and
entire lower open cells whose closures lie in it. In
particular a fit on that closure restricts to *all* the
cells assigning bonds there, even at a junction between
different subdivisions. The [cell check](../checks/cells.py)
exercises this containment with unequal cuts in dimensions
two through four.

Use the relative interior containing the midpoint of each
bond, or the center of a square for its containing closed cell.
Integer cuts cannot cross the interior of a unit coordinate interval.
Each final endpoint comes from a cube within five successive
neighbor steps of the relevant parent. The two original centers
for any width are within $r$, giving widths between $C_0$ and
$4H$. All passes and the number of colors are bounded independently
of volume. Use the mark at the lowest color in a cell to orient
its tests and transport its conjugation convention.

## 2. Filling the faces with SU(3) frames

A fit of constant $K$ satisfies
$\|f_x X_{xy}-f_y\|\le K/C_0$. Two fits on a boundary have
ratio $f'_x f_x^{-1}$ of edge oscillation at most $(K+K')/C_0$.
Rescale a $j$-cell to a unit cube, $1\le j\le3$. The aspect bound
gives uniform Lipschitz data on the boundary lattice. For adjacent
faces route through their intersection, for opposite faces use
the target diameter. This also treats two endpoints. Extend each
real coordinate of the first two rows to the whole cube with the
scalar infimum-of-cones formula, then truncate it to $[-1,1]$.
The resulting $2\times3$ complex matrix $B$ has uniformly bounded
Lipschitz constant. Near the boundary it differs from an orthonormal
two-frame by at most $C(\operatorname{dist}(\cdot,\partial)+1/C_0)$.
Consequently in a fixed thin collar its least singular value exceeds
$3/4$ for large enough $C_0$.

Add $\epsilon\, \theta Z$ with $\theta$ rising Lipschitzly from zero
on the boundary to one by the end of this collar, $Z$ uniform in
the Frobenius unit ball, $\epsilon=1/8$. The collar keeps singular
values above $1/2$. At each point outside, the probability of least
singular value at most $u$ is $\le C u^4$. To see this, a unit linear
combination of the rows has norm at most $u$. The row with larger
coefficient is within $\sqrt2 u$ of the other row's complex span.
Slice Lebesgue measure in that row, using transverse real dimension
at least four and the bounded density and support. A mesh of
$O(u^{-j})$ centers on the complement of the collar now works for
the whole map by the common Lipschitz bound. For some fixed
$u>0$ the probability of any failure is below one. For such a
successful matrix $A$ the map $(AA^*)^{-1/2}A$ is uniformly
Lipschitz by the positive spectral lower bound. Append the conjugate
cross product of its rows. This gives an SU(3) extension, retaining
the exact data, and after rescaling a bound $C'/C_0$ per bond.
This probabilistic existence argument introduces no random choice
into the test. The restriction $j<4$ is essential.

Process cells upwards. Retain the assigned bonds if the original
field fits on the entire closed cell with constant one. This is a
closed test by compactness and passes on all subordinate cells of
a passing cell. Otherwise fit the already assigned boundary. Start
with arbitrary vertex frames and correct the existing face fits in
increasing dimension, extending the prescribed boundary ratio by
the preceding argument and multiplying on the left. Subdivided
faces use the already fixed data on their pieces. All fits then
agree on intersections. This gives a bound $K$ from the previous
pass constants with no dependence on $C_0$. For a four-cell this
ends with the three-faces. Choose the first member of a fixed
ordered finite $1/C_0$-net of full frames in site sup distance
passing the **boundary** test at $K+2$. Interior frames are free.
Set assigned links to $f_x^{-1}f_y$. The new fit constant is at
most $\max(1,K+2)$, so after all passes there is a finite common
$R$. Every elementary plaquette lies in a fitted closure, hence has
chord at most $4R/C_0$. Choose $C_0$ so this is strictly below
$\eta$. Axial paths from a corner have fit error $\le C H^2 t_*$
by adjacent plaquette exchanges. Take $C H^2t_*\le1/C_0$.
This proves retention on the required window.

Apply the rule in each cell to $g\cdot X$ with independent Haar
site frames indexed by **the cell and the site**, and undo $g$ on
the assigned outputs. In particular transport the already assigned
boundary links to these frames before making a net choice. All uses
of a cell share one decision and its outputs. Draw separate frames
for two cells at a common site. This specification lets one work
in any single lift of the cell also on a torus with central flux.
A gauge $k$ acts on every copy by $g\mapsto gk^{-1}$. Passing the
test is gauge invariant and the bounds on fits in the original
frames are unchanged. The chosen marks make the law covariant under
signed permutations and conjugation as well. Enlarge windows by
the dependence range in making support decisions. Joint independence
on separated sets holds before introducing the gauge density.

## 3. One auxiliary field at both occurrences

Fix odd scale $L$, centered blocks, a rooted tree of depth $\le4L$
in each with the same law as its translates and reflected versions
(for example transport a fixed shortest-path tree by independent
uniform signed axes). Write $h_V(x)$ for the **raw** product from
its root to $x$, identity at roots. Define $a=h_V\cdot V$.
In this frame put $u=1$ inside a block and $u=(U_*)_e$ on crossings,
using the corresponding oriented coarse bond. Set
\[
 c=\exp\{\chi(\|a u^{-1}-1\|^2/d_0^2)\log(a u^{-1})\}u,\qquad
 F=h_V^{-1}\cdot c.
\]
Use a smooth cutoff in $[0,1]$, one through 1, zero from 4 onwards,
and zero Lie coordinate off the identity chart. Use the Frobenius
square here, which is smooth even at singular value coincidences.
At $2d_0$ well inside the chart, the principal logarithm is traceless
by continuity. Each eigenangle shrinks towards zero so
$\|c-u\|\le2d_0$. Reversal and conjugation commute with clipping.
Use spin seam signs only in transporting spinors. Under a gauge on
$V$ and the corresponding gauge at coarse roots, $h_V$ intertwines
the two site gauges, and $F$ has fine gauge covariance.

Write $P_M$ for the occupied band at accumulated width $M$, $S$ for
the averaging column. The arguments of the rectangular calculation are
\[
  S(F),\quad P_0=P_M(F),\quad C_{s+1}(F),\ I_{s+1}(F),
  \qquad H=P_{LM}(U_*).
\]
The actual incoming projection $P_1$ uses $V_*$ on an inner lattice
and the original $V$ at the bare cutoff. Its insertions keep these
arguments. No replacement is made in the physical action, kernels
or sources. The independence of the outgoing reference $U_*$ from
the fine tree is preserved. For any $V$ the column is smooth in all
raw fine links for fixed $U_*$ with fixed-order bounds depending only
on $L,d_0$. No derivative of a repair test is taken here.

A replicated square is trivial or a single coarse square. Each
straight root segment crosses exactly one coarse face. Telescoping
gives
\[
 \|1-F_p\|\le\eta+8d_0,\qquad
 \|F_{[Ly,Ly+L\hat\mu]}-(U_*)_{y,\mu}\|\le2Ld_0 .
\]
For any specified pair tolerance $\delta_L$ take $\eta$ first
below $\min(1/240,\delta_L/4)$, then $d_0$ small enough for
$\eta+8d_0<\min(1/240,\delta_L)$ and $2Ld_0<\delta_L$.
Both can be decreased for any further fixed graph tolerances.
In particular the new plaquettes have $w>0$ by the overlap of the
bumps near the identity. Each tree edge of $c$ is exactly one.
Thus the column and projection transport on **identical links**
including throughout failed cells. Independent caps alone would
permit an arbitrary root-fixed gauge rotation. For instance a
nonroot rotation $\operatorname{diag}(i,-i,1)$ in one of two flat
arrays reverses the real $12$ color direction on their incident
tree edge, an adjoint distance of two. See [check](../checks/repair.py).

## 4. Full change support

At an inner step compare $F$ directly with $V_*$, at the first step
with $V$. Call that endpoint $X$. Use the actual dressed comparison
from the state at $F$ to the state at $X$, even if their ranks differ.
Partition changed bonds by plaquette adjacency. Each hybrid replacing
whole components has every square from one of the two endpoints.
At the bare step both lie in the original support, at inner steps
in the common small cap. This is the reason for enforcing the cap
also on the raw-tree reference. If $Q_i v_{i-1}=v_i$ for these
hybrids, then for every incoming word $B$ and every linear column map
$\mathcal C$ one has exactly
\[
 \mathcal C(S(F)) B v_X
  =\mathcal C(S(F)) B Q_k\cdots Q_1 v_F .
\]
Existence and norm of the $Q_i$ are separate algebra estimates. This
choice fixes the starting reference before any fitted matrix is
defined, so it makes no identification of fitted entries computed
with two different conventions.

Suppose the fine and coarse plaquette windows are below $t_*$ and
the actual coarse predictor $Q(V)$ obeys the following local property.
For fine chords $\le t$ in its stencil it agrees to $C_L t$ with
each bounded tree-to-tree crossing transport on the same lift.
Ordered path predictors have this property by adjacent exchanges.
For a minimizing predictor it suffices that the rooted comparisons
form a connected finite system with positive weights, admitting
the axial frames with cost $\le C_L t^2$ on the selected branch.
Each term in the minimum is then $O_L(t^2)$, and telescoping
to the root followed by the bond minimization with one crossing
as trial gives the property. In this window an internal edge in
tree gauge differs from one by $C_Lt$ by the same sorting. A
crossing differs from $u$ by at most $C_L t+\|U-Q(V)\|$.
Take both errors small enough for the clip to be inactive. Then
$F=X=V$ there. This implication is local and requires no assumption
about the frequency of the tests.

In forming the change records include the full fine and coarse
repair reads, both tree paths for every inspected link, the clip,
predictor and placement choices, and all negative membership
answers as well as positive ones. The change set is contained
in the union of fixed enlarged stencils about failed tests. Each
failure pays for at most $C_{L,\mathrm{rep}}$ links and reads,
also for the extra tree paths. If a group of $s$ failures connects
at distance $O_L(b)$, join their centers by a spanning tree and
attach the windows. The cover takes $O_{L,\mathrm{rep}}(s)$
balls of radius $b\ge1$. A priority of an inspected component
uses its whole defining support. Hold hard arguments fixed when
differentiating smooth factors, or estimate the enlarged hard set
in the joint integral. Neither the probability estimate nor the
stationary graph bound follows from this geometry alone.
