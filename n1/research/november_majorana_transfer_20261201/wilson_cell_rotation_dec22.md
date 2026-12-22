# Rotations at intermediate Wilson roots and the two-site terms

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Input](wilson_cell_target_dec22.md).

## 1. The cells that can be cut

Use [the series (1)–(3)](wilson_cell_series_dec22.md) after
removing $E$ and assigning the fixed equations in its §3.
Fix a coefficient degree at each $B$-cell, counting one occurrence
for $Y_z$, two for $\mathcal Q_z$ (also with $t_z$) and one for
each transported ordinary gluino. Keep the centered expression
$Y_z^2/2-\mathcal Q_z$ together at this degree. An occupied cell
has at least one occurrence. Fixed equations assigned to $O$
will be treated separately from this degree.

Take all $b$-cells meeting the compact support of the external tags.
Their number is bounded since $ab=1/36$. Their $B$-cell corners are
the vertices of a disjoint union of trees. In each large cell use
the [prefix construction §2](wilson_forest_graph_dec19.md), blob
**17336b63f6d519212d81c20df53a13e27271723e**, at side $b/B$,
replacing each coarse step by $B$ straight fine steps.
Indeed at a site $u$ in small cell $z$, the first ternary places
run exactly to $z$ and the remaining places are the path inside
this small cell. Each nonroot vertex has a unique parent. Different
tree edges are bond disjoint. In addition the product along a
terminal axis runs in this tree to its last small corner
$z_*$ and then uses a straight final piece of $B$ steps to the next
large root. This final piece is outside the internal grid tree.
No identification across large trees is used in the calculation.

Distances of small corners in the next two paragraphs are measured
in units of $B$ with the periodic maximum norm. Designate the following
bounded set of special vertices, called fixed vertices below.

* Include every large root and the four $z_*$ in its large cell.
* Include all small corners with a fixed assigned equation, and the
  small cells containing the sites and link ends of $O$, whenever
  these are in the selected large cells. One may also include all
  their immediate neighbors there.

Keep *all* tree edges starting within distance one of an occupied
or fixed vertex. On every other internal tree edge choose its middle
third. This segment is used only as a whole in the paths to small
corners and to the terminal ends. No internal path of an occupied
cell uses a bond of this segment. A clover leaf from a neighboring
cell could touch an axis on a shared face, which is why the rule
keeps the neighbors as well. All uses of $O$ and the fixed equations
are excluded. For a term of $O$ lying just outside the selected large
cells the same exclusion follows by including the incident cells
inside, or by shortening the middle third to a subsegment of length
at least $c_O B$ avoiding the bounded number of bonds of $O$.
All choices can be fixed before integrating the gauge field.

Apply [segments (2)–(3)](wilson_cell_strips_dec22.md) to all the
chosen segments. On edges $T$ choose the nonconstant part and mark
their origins. On all remaining chosen edges use the constant part.
For given $T$ the extra price is
$$
                            (C e^{-c B/\beta})^{|T|}.                \tag{1}
$$
The bound is to be applied simultaneously with the other selected
segments below. On each edge of $T$ the middle product in the
carriers has become a fresh fixed matrix, integrated after the
estimate. The nonconstant Fourier entry of the physical product
on that middle segment remains present. On each edge taking the
constant part the **whole** edge product becomes independent Haar,
since its two outside pieces are fixed during the fresh integration.
This replacement concerns the complete occurrences of the edge in
the carriers. If a local polynomial uses an outside piece separately,
it remains at its original value.

## 2. Independent rotations of the remaining trees

Delete just the edges taking the constant part. At a component
containing a large root the transport at that root stays the identity.
At the top vertex of every other component, the transport to its
large root is an independent Haar rotation. In fact order the
deleted edges away from the large root. Given all previous rotations,
the product up to the next top vertex multiplies a fresh Haar variable
by an already determined matrix. This is a triangular change on
probability Haar at fixed physical links and fixed fresh matrices
on $T$. The additional Fourier factors of $T$ are independent of
the variables of the deleted edges. In particular a carrier to a
distant endpoint now uses only the rotation at the top of **its**
component and the suffix to its endpoint.

Here is the identity under the original weight. Let $U$ stand for
all physical links, $d\nu(U)$ for their Wilson weight times Haar
divided by $Z_1$, $J$ for the deleted edges and $V_e$ for the
fresh variables on $J$. Keep the $T$ variables fixed and all their
Fourier entries in $A(U)$, along with any factors independent of
these $V_e$. In $F$ include all remaining insertions, with the
original fermion integral performed linearly at $U$. Denote the
two outside pieces of edge $e$ by $L_e(U),R_e(U)$ in product
order. With $P_e$ the transport already reached at its parent,
the identity is
$$
 \begin{aligned}
 &\int d\nu(U)\, A(U)
     \int\prod_{e\in J\ {\rm deleted}}dV_e\,
          F\big(U,(P_e L_e(U)V_e R_e(U))_e\big)\\
 &\qquad=\int d\nu(U)\, A(U)
     \int\prod_{e\in J\ {\rm deleted}}dS_e\,
                                F\big(U,(S_e)_e\big).
 \end{aligned}                                                       \tag{5}
$$
The argument at edge $e$ is the accumulated transport at its child.
Between deleted edges one multiplies on the right by the actual
retained suffixes (with fixed fresh matrices on $T$). Hence $P_e$
depends only on $U$, fixed data and earlier fresh variables.
Conditional left and right Haar invariance gives (5) by integration
from the last variable back to the first. Its Jacobian on the
product is one. The coefficient expansion on each deleted edge was
permitted because only its entire middle segment entered the
transport. Thus there is no unlisted occurrence of $V_e$ in $A$ or
as a separate part in $F$. All physical link dependence of the
action, fermion minors, local leaves and spectators is retained
on both sides. Independence holds only in these inner integrals.
No corresponding claim about the physical Wilson links is needed.

Each terminal observation in a selected large cell uses the rotation
at the component of its $z_*$, the suffix there and its final
straight piece. Carriers to the assigned equations stop inside
the component of a fixed vertex. These observations explain the
inclusion of all fixed vertices, even when a particular Fourier
label vanishes. No gauge transformation has been performed on an
insertion without transforming its spectator. The rotations above
are integration variables from the inserted Fourier identities.

For counting, mark all occupied and fixed vertices and the origins
of $T$. Join marked vertices whenever their corner distance is at
most eight. Use the connected sets of this graph, including single
vertices. They may overcount actual connections. Indeed every retained
tree edge starts within one of a mark and ends within two of it.
Consecutive retained edges therefore use marks in the same connected
set. Every component containing one of the carriers has a marked
endpoint. Its remaining tree bonds lie in cells at distance at most
one of those marks, with an extra endpoint at distance at most two.
Local leaves enlarge this by at most one. Thus distinct connected sets
cannot interfere on the retained bonds. Original factors of $O$
have bounded total degree and can also be avoided as in §1.
Terminal final pieces in unselected large cells are treated in §4.

Consider a connected set with neither a fixed vertex nor an origin
of $T$. At degree one the lone occurrence has zero rotation average,
also for an ordinary row. With two occurrences there are just these
possibilities.

* In one small cell the term $Y_z^2/2-\mathcal Q_z$ vanishes on
  averaging, by (2) of the series. The term $t_z\mathcal Q_z$
  survives with its actual coefficient. Terms involving ordinary
  gluinos can survive too.
* In distinct small cells, one occurrence in each, the two must
  be in the same remaining tree component. Otherwise one independent
  rotation kills the term. In the common component projection on
  the two adjoints gives the inverse adjoint metric times one third
  of the inner product in transported color.

In each surviving case one relative path from $v$ to $u$ remains
between the two positions. For an already invariant pair this
is also the path in (2) of the series. Its bonds are the two
suffixes after their maximal common prefix. A coincidence gives
the empty path. For fermions the original spin signs and the order
of the fields remain. This reduction does not split their Grassmann
integral from the rest of the word.

## 3. Attenuation including the endpoints

Let $d(u,v)$ be the number of bonds of the relative path. For each
such two-occurrence set the price beyond the site weights and
$C$ per occurrence is at most
$$
                            e^{-c d(u,v)/\beta} .                   \tag{2}
$$
In fact the longer suffix has length at least $d(u,v)/2$.
By the digit bound (3) of the prefix construction, it has a
straight piece of length at least $d(u,v)/28$. Remove the bounded
number of bonds used by the two clover leaves or $O$. For all large
enough $d(u,v)$ a remaining straight piece has length at least
$c_O d(u,v)$, with $c_O>0$. All smaller distances cost a constant.
Split the relative path at that piece and at its corner if needed,
using bounded-dimensional end sums. By the separation of marked
sets the selected piece is used by no other carrier. In particular
a carrier whose former prefix passed through this set has lost
that prefix by the exact rotation integral. Apply segments (1)
on these pieces and the selections of §§1 and 4 in one operation.
Local links of $O$ and the nonscalar clover entries are bounded sums
of products of single-bond entries. There is no absolute value on
the fine integrand. On sets with three or more occurrences one
may keep each path separately, with its own matrix entry, using
the other paths of segments (1). Resolving the bounded number of
local indices per occurrence costs $C$ per occurrence, regardless
of how many other paths share a bond.

For a common small cell the sum of (2) over both positions is at
most $C B^4\beta^4$. Indeed tree distance bounds coordinate distance
from above in the sense $|u-v|_1\le d(u,v)$. For two distinct cells
the bound is instead
$$
 \boxed{\displaystyle
       \sum_{\substack{u\in z+[0,B)^4,\ v\in z'+[0,B)^4\\
                         {\rm fine\ sites}}}
                  e^{-c d(u,v)/\beta}\le C\beta^8 .}                \tag{3}
$$
Here use zero for a pair with no common component. To check the
geometry, the two corner paths agree up to their last common
vertex. If one small corner is an ancestor of the other, the
path between the two sites passes through the descendant corner.
Indeed the ancestor's interior path cannot cross the boundary
step into the descendant cell. If neither is an ancestor, both
corners lie on the relative path. Hence at least one of the two
fixed corners $w=z,z'$ belongs to this path. Bound by the sum of
the two products of $e^{-c|u-w|_1/\beta}$ and
$e^{-c|v-w|_1/\beta}$. Each individual lattice sum is at most
$C\beta^4$. This saves the free translation of the pair, including
for adjacent cells.

## 4. Observed products, including unbounded spins

Take the middle third of the **final** piece of each observed
product. These intervals are mutually disjoint and disjoint
from the grid edges in §1. Shorten each to avoid the finitely
many links of $O$, as there. If there is no occupied cell or
assigned equation within one of its $z_*$, the interval is used
by that observation alone. In particular every possible
overlap with a clover based in a different large cell has been
tested. All nonzero Fourier labels for this observation together
cost $C_s e^{-cB/\beta}$ by segments §3. Zero labels cost one.

Otherwise this is one of only boundedly many observations, since
the $z_*$ are on the large grid shifted by $B$ along their axes
and the support is bounded in physical units. If needed include
as additional fixed vertices all small corners in the selected
large cells within one of such a possible $z_*$ outside them.
These vertices can be fixed from the support before any placement,
and their total number is bounded. For a selected large cell its
$z_*$ was already fixed. Use the one-bond test of segments (4)
on the shortened interval. Besides the observation itself, the
total doubled spin using that bond is at most a constant times
one plus the number of occurrences in the neighboring small cells
and the fixed equation count there. Only the final piece reaches
that bond from the terminal grid. The other carriers there are
the internal site paths and local leaves, all of bounded spin per
occurrence. The component rotations of §2 do not change this
count. Thus these observations together cost at most
$C_s\beta^{D_s}$ times a constant per occurrence, absorbing the
fixed powers of $1+p_e$ of segments (4). The price is needed
only if a fixed vertex or one of its marked neighbors has an
occurrence, or an equation was assigned to $O$.

In either case every neighboring occupied cell is grouped with a
fixed vertex. All pieces of §3 used for (2) are therefore disjoint
from the selected observation segments and their remaining carriers.
When there is no neighboring occupation or assigned equation use
only the first bound, also at a fixed vertex. Thus the free
observations contribute a total factor at most
$(1+C_s e^{-cB/\beta})^{N^{B_0}}$, and their terms with any nonzero
label cost at most $C_s N^{B_0} e^{-cB/\beta}$ for large $N$.
All estimates include the Fourier weights and apply to the
physical numerator with its unchanged divisor.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
