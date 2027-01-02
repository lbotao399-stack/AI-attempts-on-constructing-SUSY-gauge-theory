# Physical gauge variations with a common open ket

OpenAI Codex, 2027-01-01. C14.2, C17, C18. Apply
[the varying-width estimate](../../research/overlap_adjoint_20261205/overlap_division_widths_dec25.md)
and [the joint graph argument](../../research/overlap_adjoint_20261205/overlap_ap_graphs_dec25.md).
We use [connectors](connectors.md) and the fitted, physical
history of [radius](radius.md) with the SU(3) law unchanged.

## 1. Variable gauge stencils

Use commuting labels with radii of sum at most $R_g$ on
\[
  Y_j=(au)^4\sum_{o\in\Lambda_l} f_j(ao)\,
                H_{j,o}(U^{(l)}),\qquad u=3^l\le n/32 .
\]
Each tag chooses its own measured width and a fixed-radius
gauge singlet stencil at that resolution, bounded by one.
Take $|f_j|\le1$ supported on a common physical box $B$ with
$(au)^4\sum_o|f_j(ao)|\le C_B$. For $u<h_*=\lceil
y(\log y)^{3/2}\rceil$ require six uniformly bounded group
derivatives, otherwise allow Borel tests. Their exponential
costs at most $e^{C_B R_g}$ in the absolute coefficient sum.
Use distinct square-zero labels, including on repeated tests.

For $u<h_*$ one has
\[
       \int|Y_j-\mathbb E_0 Y_j|^2\,d|\rho_t|
                             \le C_B L^{-N/5}.                       \tag{1}
\]
Here is a two-label proof which suffices at arbitrary gauge
radii because of the deterministic exponential bound. In
moments §3 the first integration may now use
\[
 Q_N=C(1+y)^C \exp(C(1+h_*/b_y))=L^{o(N)}
\]
as input cost in place of its polynomial. Indeed pull each
stencil back along a bounded number of straight runs of
total length $\le C u$, connected to its root by boundedly
many such runs. Include every incident branch test. Cutting
at length $b_y$ costs $C(1+u/b_y)$ cover balls. At a hit
there are $\le C(1+h_*)^4$ possible roots. Distributing
six derivatives on products in either orientation with
the allowed quadratic distance weights costs at most
$C(1+h_*)^{18}$. These costs, $u^4$ and all fixed support
moments fit in $Q_N$. On an intact chart retain protectors
on every possible regular non-tree argument. The enlarged
held set in hybrid §1 now costs at most $C_L(1+h_*)$
links per insertion, including the tree slice and the
branch and choice windows. Components §4 gives a fixed
polynomial cost in the total enlarged size. Frozen links
keep their values.

Equivalently split off the flat constant, retain the good
masked difference, and attach each failed difference to
the packing entries on the path support. Include the tests
of the entire support before identifying components.
A selected failure needs at least one actual assigned flag,
and the assigned sets recover the old packing. The hit
majorant for an inserted vertex after rescaling by $1/Q_N$
can be made $\le (1+y)^{-20}$ with spare cover exponent.
A parent of cover $m$ has at most $C(1+b_y)^4m$ child
sites, so the unordered tree sum at that vertex costs
at most $\exp(C(1+b_y)^4m(1+y)^{-20})\le e^m$ with twice
that hit allowed for descendants. Increase the polynomial
power for any further fixed hit conversions. Reserve one
factor $e^{c S_y^2}$ per original packing entry as in
startup §2. Thus the connected and exceptional sums retain
their estimates on undoing the rescaling. This explains why
the length costs a cover exponential and no exponential in
the enclosed four-volume. Since $h_*/b_y=O(y/\sqrt{\log y})$
the cost is subexponential in $N$.

Only the original and conjugate marks are required.
Apply moments §3 with $Q$ replaced by $Q_N$ enlarged by
the later fixed polynomials. The same proof after removing
the flat constants bounds the variance by
$e^{C A_t}(1+d)^C Q_N^C(a^4+L^{-14(N-t)/5})$. This implies
(1). Centering uses the **actual** mean, by the empty
output evaluation. Interpolate the exponentials to replace
all such tags by their means. Cauchy–Schwarz and (1) cost
$C_{B,R_g} L^{-N/12}$ including any fixed $e^{C A_t}$ by
delay. This error is invariant under joint gauge rotation
before an external multiplier. The orbit average in births
§4 can therefore pay the absolute tree series also in its
presence.

Put $h=3^k$ the first width with $ah\ge y^{-3}$.
For $h_*\le u<h$ the analogous integrated absolute error
per tag is bounded by
\[
       C_B K_t'[(au)^2+y^{-9}].
\]
For the first and conjugate second moments of $Y_j$
expand the sites before taking absolute values. Each term
uses boundedly many disjoint straight edges at width $u$
after repeated edges are identified. Apply smoothing §4
with $A=30$ to both the empty coordinate and the complete
row, keeping their respective original masses. Under
independent Haar disjoint stencils have zero covariance
and the others have bounded overlap, giving variance
$\le C_B(au)^4$ by the absolute weights. Replacing the
Haar mean with the original vacuum mean costs $O_B(y^{-30})$.
Cauchy–Schwarz gives the assertion. Thus replacing all
these tags as well costs at most $C y^{-5}$ including
the fixed volume factors and orbit estimate.

## 2. Observed arguments

Let $W$ consist of the full measured grid at width $h$
and a fixed finite polygon family of lines §2 with the
same ticks, lifts and roundings. All fixed positive-width
grids are coarser eventually. Extend the measured depth
with empty lists as needed. Let $A$ consist of the full
auxiliary history from fixed level $s$ through zero with
the marks and draws of those steps. Take $s<t-1$ after
delay. Denote fine product probability Haar by $H$.
In the gauge exponential write $\bar E$ for the factor
at $u<h$ with means substituted and $E$ for the remaining
factor, which depends on the width-$h$ grid alone.

Take the elementary lists of births, the gauge list above,
and the whole renormalized current and pair list of radius
§1 inserted at $t$ by matching §1. The latter uses the
marked scale-$t$ clover and its own complete counterterms.
Normalize by the original $\mathcal Z$. Use the centered
or restored choices at the moving output in incident (1),
then act on that output by the inserted words. Order
elementary equations, ordinary labels, renormalized labels
and final output slots in that order, using the homogeneous
sign of matching §1. When moving $p$ odd inserted letters
to the left of $q$ output slots use $(-1)^{pq}$ also for
$p=q=1$. Write $\nu$ for the resulting measure on $(W,A)$
with the ket open at $s$. Write $\nu_{s,u}$ for the same
auxiliary measure on $A$ with just renormalized marks at
$u=t$ or $N$. In summed coefficient variation, Hilbert
on each open ket, we have
\[
 \|\nu-\bar E\, W_*(\widehat Z E\,dH)\otimes\nu_{s,N}\|
        \le C\{y^{-1/100}+L^{-(t-1-s)/40}\}.                       \tag{2}
\]
Constants may depend on the physical box, fixed geometry,
$s$, prescribed stencils and radii. The actual remaining
integrations on the ket have operator norm at most one
at each step by the bound $L^{-1/2}e^{|z_j|/2}<1$ and
exterior powers. Probability kernels cost one. The full
new observation costs at most $e^{C V_t}$ by matching §1.
Apply connectors (2) and §1 before projecting. This leaves
$\bar E,\widehat Z,E$ multiplying the fine link and auxiliary
measure $\sigma$ of the renormalized experiment alone at
$t$. Its summed variation is at most $K_t' e^{C V_t}$.
Its $A$ marginal is $\nu_{s,t}$. Rotations act unitarily
on the output and jointly on draws. Hence its individual
coefficient variations are invariant. Since $h\mid L^{N-s}$
eventually, all auxiliary sites at $s$ are grid corners.
The rotations away from those corners fix both the observed
history and the output.

## 3. Exact elimination before the comparison

Subdivide collinear polygon intervals at their endpoints,
identifying common intervals. Let $S$ be the distinct
rounded endpoints. Eventually each width-$h$ cell contains
at most one, by fixed positive separation. For $v\in S$
include the fundamental digit connector $T_v$ to its
cell root in data $D$ along with $W$. Rotations away from
grid corners and $S$ fix all of $D,A$ and the output.
Average the tree in $\widehat Z$ by these rotations.
In a cell without an extra point use births §4. With one
extra point eliminate the branches off its ancestor chain
first. On that chain integrate the internal rotations in
order, giving independent Haar up to the total product
$T_v$ with its fixed spin transition. All occurrences
use this one chain, reversing the same edges as required.
The two extra grid connectors depend already on $W$, the
other blocks are numerical. This gives an exact factor
on $D$ despite microscopic shared edges.

We claim
\[
  \|(D,A)_*\sigma-D_*H\otimes\nu_{s,t}\|
          \le C(1+y^{13}) K_t'e^{C V_t} y^{-30}.                   \tag{3}
\]
For each nonaxial polygon interval choose a private open
interior as in lines §2 away from the other intervals and
all endpoints. In a direction of largest slope there are
$\ge c/\eta$ runs of length $\ge\eta/(2a)-2$ there with
distinct rounded values of one transverse coordinate of
nonzero slope. Here $\eta=1/\lceil a^{-1/4}\rceil$. At
most $C(1+d/(ah))$ values lie on the corresponding grid
layers. A remaining run misses the grid bonds. For an
axial interval off the grid take a private axial subinterval.
All connectors $T_v$ stay within $Cah$ of endpoints. Apply
smoothing §4 with $A=30$ on the private piece retaining
both sides, other products and auxiliary data. This replaces
the whole interval by an independent fundamental Haar draw.
Later insertions see no such selected microscopic link,
so apply their operator sum on the vector comparison at $t$.

In the remaining marginal, off-grid-line endpoints appear
only in their own connector. Their individual site rotations
give independent Haar there exactly. A point interior to a
grid line has one nonzero cell offset, so its connector is
a straight subinterval. Split lines at the actual rounded
vertices, including nonzero one-bond pieces. Replace all
pieces of length at least $h_*$ by smoothing §4. There are
$O(1+y^{13})$ pieces since $(d/(ah))^4\le y^{13}$ eventually.
Every short piece has a distinct off-corner endpoint,
as $h>2h_*$ and distinct polygon endpoints have fixed
separation. With long products removed these endpoints are
leaves, so site rotations give independent Haar exactly.
These operations on fine Haar are equalities. Multiplication
in order and projection preserve the variation bound.
This proves (3) without requiring separation of a fixed
endpoint from the nearest moving grid vertex.

The two measures of (3) have the same transformation under
remaining rotations, including the unitary on the open
output. Average the absolute coefficients of the factor
on $D$ inside the variation of **each** coefficient of
the difference. Jensen for the rotations already used,
then births §4 for the full orbit, cost $A_R$ times
$e^{C_B R^2}$ for the bounded extra blocks. This justifies
multiplication even when a tree uses unboundedly many
widths. Multiply by the gauge factors, project to $W$ and
undo the elimination on Haar. Finally replace $\nu_{s,t}$
by $\nu_{s,N}$ using matching §3 at $s$ with pending lower
scalar factors. Its cost $C_{d,s,B}L^{-(t-1-s)/20}$ fits
$L^{-(t-1-s)/40}$ after delay. This proves (2).

## 4. Fixed grids and local readings

For a full fixed positive grid refining the extra widths
with no separate polygons, and just the three centered
grid classes, the error in (2) improves to
\[
 C\{a^\epsilon+L^{-N/12}+y^{-6}+L^{-(t-1-s)/40}\}.                  \tag{4}
\]
Here replace only $u<h_*$ by their means. At gauge degree
$l$ first choose the $l$ sites and include their stencils
together with the fixed grid in the long comparison. The
resulting common subdivision has $\le C(1+m+l)^2$ intervals
for $m$ fixed-grid edges by pairwise intersections and
endpoints. Every interval has length at least $h_*$ by
ternary alignment. To eliminate the forest first use the
finest grid among the chosen widths and the observed grid,
which still divides $L^{N-s}$ eventually. In applying (3)
only needed products may be retained. If the entire
elimination grid is also needed for the tree, one can
instead project first using the invariance of each
gauge stencil under the eliminated rotations. In that
case average off the **fixed** grid, keeping the scalar
stencils unchanged. The resulting tree factor is a
function of the fixed grid alone. This last argument uses
a grid finer than the auxiliary level in physical units,
so its corners contain the auxiliary sites. One may always
refine by a fixed ternary power to ensure this. Now the
selected products suffice. Their cost sums with
$(C_B R_g)^l/l!$ even with the quadratic interval count.
Use smoothing §4 at $A=30$, $m=O_B(d^4)\le C_B y$,
and the sharpened grid bound in connectors §3. This
proves (4) with the indicated mean threshold.

On a compact auxiliary box keep the local history and
all fixed-level coordinate slots through $s$ of radius
§1. Their evaluation costs only a fixed factor on the
difference in (2). On the leading product use radius
(3) after projecting to those arguments. The Haar factor
has the uniform orbit bound and the gauge exponential
bound. This gives a constant independent of $d,N$ and
the label count after delay, also for arbitrary joint
bounded Borel tests of $W$ and the compact history. The
growing-volume bound is on these local readings. The
unprojected leading ket on the entire array was never
assigned that bound.
