# The measured contact at a centered digit

## A free subinterval on every coarse edge

Put $u=\min\{3^k:3^k\ge y^7\}$ in fine sites.
Use the [actual digit rules](means.md) and the
[centered connector](connectors.md). A nested match
of equal rules cancels its common suffix exactly.
If a remaining digit path has places below $u$, split
it before the first such place. Its higher part is on
the $u$ grid. Its lower part stays strictly below the
upper faces of one half-open $u$ cell. This follows
inductively because the digit goes first to the center
then to the lower corner of the chosen child. The
reversed word uses the inverse split. A word starting
below $u$ may have **both** ends inside a cell.
The two direct rules at fixed positive widths have
no such remaining low part on a cutoff tail. A
zero digit of the centered rule retains the actual
eight-run loop in [the counterexample](network.md).

Fix $b$ low words, allowing repetition. On **each**
$u$ edge an interval of length $c_b u$ is untouched
by these words, for a constant depending only on $b$.
Here is the verification. Only a cell at whose lower
corner this positive edge starts can contribute a
bond. Follow the last third of the edge recursively.
At the first $b+1$ levels mark the middle third of
the current interval for axis 1, and its first third
for axis 4. On axes 2 and 3 the inward run has an
earlier transverse displacement and the outward run
has a later one. Neither is on the edge. On axis 1
the inward run uses only the first third and the
outward run has a transverse displacement. An
intersection in the marked middle third therefore
requires descent into that child. On axis 4 only
the outward run can be on the edge. It meets the
first third only when returning to the first child,
and subsequent runs are confined to that child.
A path starting at a lower level is already confined
to its starting cell. Thus one word can use a
positive length of at most one marked third along
this chain. Reversal preserves the assertion.
At least one marked interval is free. One can
also split it at all $2b$ endpoints and use a
longest piece, of length at least
$u/(3^{b+1}(2b+1))$ up to bounded endpoint losses.
In particular this exceeds $y^6$ on the tail.
The same conclusion holds for paths on locally
identified sheets before the final projection.
It concerns the **unused interval**, with no
claim of independence of the low words.

## What to retain on subdividing a line

Use the large measured graph $W$ of
[the graph comparison](graph.md), including its
fixed positive projection and fixed polygons. The
grid of $W$ is coarser than $u$, eventually a multiple
of it. Also allow polynomially many $u$-grid edge
products. A fixed axial product on a line of that
grid can end in the interior of an edge. For each
such interior vertex $v$ write $P_v$ for the actual
straight transport from $v$ back to the lower
corner. Use the same $P_v$ at every occurrence.
For other vertices use the identity. The same rule
applies to **every** low endpoint before specifying
a graph test. Keep the known spin and component
transitions with the ordered matrix entries.
For this calculation put the connected transports
in a parallel frame, with the lifting translations
restored also on the partial products.

For a low word $R_i$ transporting from $v$ to $w$
write $Y_i=P_w R_i P_v^{-1}$ and restore the outside
$P_w^{-1},P_v$ on this occurrence. This removes
the rotation at every interior vertex of a $u$
edge from $Y_i$. Keep the rotation at a genuine
off-line end. Such an end is contracted in the
actual reference moment below. It is neither a
retained point nor a vertex of an axial observation
on a $u$ line. A fixed axial observation on any
other line has a private macroscopic interior after
splitting its own collinear intersections. Only
polynomially many bonds there can be in low words.
A fixed nonaxial representative has the private
interval of [the graph calculation](graph.md),
avoiding the polynomially many occupied straight
lines. Thus on this list those observations can
first be integrated by [the long estimate](intervals.md).
The same reasoning applies to the unmarked law.
The case with active rays is treated separately
before invoking this calculation.

On a product of the $Y_i$, conditionally on
the remaining arguments, every interior $P_v$
visible outside this product can be integrated
by an independent site rotation at $v$. This
statement follows by inserting independent
rotations, then changing from each rotation to
its resulting $P_v$. All full edges are unchanged,
through rotations cancel and none of these sites
belongs to $s_0$. The statement includes the
vertices used by the Borel arguments. Thus even
when a measured endpoint and a low endpoint agree
one integrates **one** shared product there. It
would be incorrect to replace a bare low word by
its scalar expectation before these changes.

## A tensor on the exposed edges

For any sublist $A$ of low words, regard the full
products $g$ of the $u$ edges as variables. On each
edge used by the outside paths $P_v$ choose a vacant
subinterval by the first section for these words only,
with endpoints of the involved $P_v$ outside its
interior. Use the first qualifying interval in the
specified positive order, breaking equal lengths by
the earlier initial point. A $P_v$ meeting the
interval equals the whole edge $g$ times the inverse
of the last segment from the upper corner back to
$v$, in the corresponding transport convention.
Indeed the two successive segments multiply to $g$.
This rerouting is an exact matrix identity.

Let $c(A;g)$ be the reference expectation of the
tensor product of these rerouted $Y_i$ at fixed
$g$, with $c(\varnothing;g)=1$. In this evaluation
$g$ is an external matrix, the other factors use
their actual unmarked links. Group the remaining
local supports at distance $M^{1/2}$ as in
[the local reference](local_network.md), with independent
reference evaluations on separate groups. One can
use the containing $u$ cells for this grouping,
joining cells in the same group when their distance
is at most $M^{1/2}$. The constancy of the component
frame change and the common correction primitive
on each group give the corresponding transported
tensor on every return. The definition uses just
$A$. For a matrix contraction its norm is bounded
by a list constant, since all the inserted matrices
are unitary and the reference evaluations positive.
For one fixed edge and vertex, for example, keeping
a last segment inverse also in a second word may
change this joint tensor even when each one-word
average is zero.

For each product of actual $Y_i$ at a positive
physical gap, with all the exposed factors as above,
one may replace it by $c(A;g)$ and integrate the
distinct $g$ with independent probability Haar. The
cost in variation is
$$
                         C e^{-c' y^{1/40}}.                       \tag{1}
$$
In fact after the rerouting the chosen interval
is private to its **full** $g$. Average it by the
first length of [the interval proof](intervals.md),
including all other full edges used in this
assignment. The $P_v$ outside were already changed
to independent variables by rotation. All remaining
walks have total length $O_b(u)$ with $O_b(1+\log y)$
runs. Split each axial line at all collinear ends,
identifying common bonds. On pieces of length at
least $y^{4/3}$ apply the second length of that
proof, at the gap, to their entire products. Do
so too on the unmarked reference. For a shared
negative run integrate the inverse of the same draw.
What remains has total length at most
$C_b y^{4/3}(1+\log y)$ and fits
[the short comparison](local_network.md). The
coefficients after all splits are bounded in
fixed matrix dimensions. Any cost of splitting
internal indices here is at most
$\exp(C(1+\log y)^C)$ and is absorbed by decreasing
$c'$. Borel observations now depend only on the
independent products and the retained data. This
proves (1), including the case of no low words.
It also proves that two legal choices of vacant
interval have the same integrated limit, by
applying the comparison twice on the unmarked
reference. No short segment in a low word was
declared to have Haar law without a length estimate.

## The local incidence rule

At physical resolution $\rho>0$ use the smooth
plateau $\eta$ equal to one through radius one
and zero from radius two. On each physical argument
$x$ multiply by $1-\eta((av-x)/\rho)$ for the
specified point $v$, using the local periodic lifts.
For low word $i$ take the product $G_i$ of these
factors over the physical arguments at its cell
corner. This covers all short positions since
$au\to0$. At every fixed $\rho$ their distance
on a surviving term exceeds $\rho/2$ eventually.
No mask is applied between physical arguments.
Compute the moments $c$ on the low positions alone.
Products in the next display are external tensor
products put back in the order of their indicated
labels, with all $g$ shared. For arrays on subsets
let $*$ denote their convolution over ordered
complementary subsets. The array with value one
at the empty set only is its unit. Set
$Y(A)=\bigotimes_{i\in A}Y_i$. Use the measured entry
$$
       \sum_{\substack{B\subseteq A\\\mathrm{low\ sublists}}}
       c(A\setminus B;g)
       \left(\prod_{i\in B}G_i\right)
       (c^{-1}*Y)(B),\qquad
       c^{-1}=\sum_{\substack{0\le k\le |A|\\\mathrm{finite\ series}}}
                                      (1-c)^{*k}.                 \tag{2}
$$
Restore every external partial product and all
high parts, including the exact common birth
coefficients. This is the additional measured
contact for centered low digits. Direct nested
rules with identity zero digit at fixed widths
do not require it. The contribution relative to
the literal expression uses the same sum with
$\prod G_i-1$. Thus its inverse on the stored
assignments is explicit, supported on incidences
within $2\rho+O(au)$ of a low component. A
sublist uses its own arrays from the same family.
With no physical labels (2) is the actual full
product, exactly, by subset inversion. The
construction uses no physical or spectator data
in the reference tensor. Correlated short pieces
within a specified subset have a **joint** moment.

On applying (1) to the actual factors left on
a nonempty $B$, every term has the same mask
on all of $B$, including positions used up in
a number. The result at leading order is
$(c^{-1}*c)(B)=0$. All other functions of $g$
and exterior $P_v$ remain inside the same bounded
test. Only $c(A;g)$ survives. This proves
the comparison with the corresponding **unmasked**
unmarked moment of the whole list by the same
calculation at empty physical argument. In
particular the two-width equal-corner coefficient
is the loop trace in [the shrinking calculation](resolution.md),
including all zero digits.

## One positive law for all assignments

For the leading comparison it is useful to keep
a single probability on the measured links. On
the simple cover in a given sector choose a
uniform random cut in each axis, trivialize the
component and correction data on the resulting
open box and use the common product of the
unmarked periodic simple reference vacuum laws
there. On the crossing edges use independent
Haar with the prescribed transitions. Transform
back to the fixed representatives. If necessary
average over the actual vertex actions. The
internal law is already invariant under connected
site rotations, as are the attached crossing
edges. This is a comparison measure only. It
does not occur in the physical denominator.
For each fixed list of low words the chance of
a cut hitting one of their lifted groups, even
including its coordinate span, is at most
$C(1+\log y)^C M^{-1/2}$. On the complementary
event the joint local moments agree to the
error of [the short estimate](local_network.md)
and the two length estimates: each group fits
the common chart and separated groups decouple
before winding. Edge products crossing the cut
can use their crossing Haar draw if private, or
a vacant interval avoiding that one bond.
Every occurrence of the same edge is kept.
The short-stub changes use actual shared vertex
rotations on this law also. Thus (1) holds with
the **same** positive comparison for all assignments.

One may compare instead with the positive law
$\gamma_t$ of [the original graph proof](network.md)
after multiplication by its unnormalized mass $m_t$.
In the pure calculation take the retained level
$t$ in place of $s_0$. Its cost $\exp(C A_t)$
and the complete-line row norm have logarithms
bounded by $C(1+\log\log y)^2(\log y)^{1/25}$.
All separation and spare powers above still hold:
$H_{u_0}/H_t$ exceeds every polynomial in $y$
and the new terminal cost is absorbed in (1).
Testing by the complete-line row gives the same
comparison on $m_t\gamma_t$, with error (1).
Multiplication by a polynomial insertion at $t$
costs at most $\exp(C V_t)$ times this estimate.
If $m_t=0$ the unmarked vector at this stage
vanishes. This proves agreement on the common
measured domain without any uniform lower bound
on the mass of an individual sector.
