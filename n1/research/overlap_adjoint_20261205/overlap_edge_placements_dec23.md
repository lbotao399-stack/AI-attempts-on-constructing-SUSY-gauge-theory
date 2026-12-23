# Counting transported endpoints and retaining their diagonal

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use [the path and test rules](overlap_edge_target_dec23.md)
and [segment replacement §§1–3](overlap_edge_segments_dec23.md).

## 1. Position powers

At fixed positions call a label carrying one adjoint to its cell
corner an endpoint. Take $s$ such labels of weight $a^2$ per fine
site for this count. Multiply the result by the actual extra powers
as needed. Keep the grid test $h$. The remaining factors can be
local entries of the segment estimate, with its polynomial costs,
at these sites or at other specified positions. They obstruct reducing
a long segment only in boundedly many neighborhoods of radius
$C\beta^6$. All positions are in a fixed physical box enlarged
by the finite path lengths. Constants can depend on the fixed
orders. Scalar multipliers bounded at each placement can be kept
in the counting. Use $A=\lceil\beta^{11}\rceil$ and the longer
$P=\lceil\beta^{14}\rceil$ of the path prescription.

Apart from negligible integrated errors, every endpoint must be
within fine maximum distance $2A$ of a different endpoint's path
or a grid line (include all grid lines through the working cells).
Indeed otherwise the last $A$ bonds exist and avoid all other
paths and lines. The longest of at most six runs, after removing
the bounded number of local neighborhoods, has a subsegment of
length at least $c A$ unused elsewhere. Its one adjoint has
zero fresh Haar integral. This argument still works with additional
prefixes confined to the grid lines.

As in the [Wilson position count §2](../november_majorana_transfer_20261201/wilson_magnetic_density_dec23.md),
use a directed arrow to a witnessing path, or to a fixed sink
for the grid. This is a counting argument only. Each coordinate
of the first position is at most the corresponding coordinate
of the target plus $2A$, by monotonicity in the common lift.
The seam is outside the enlarged support. For $c$ directed cycles
containing $v$ labels, each cycle has length at least two and
all its positions are within $2sA$ of one another. Choose the
first in each cycle freely at cost $C b^4$ and each further
position at polynomial cost in $A$. Once its target is known,
a noncycle position has at most $C b(1+A)^4$ choices from the
length of that path or all the relevant grid lines. Following
the remaining arrows backwards gives, after the $s$ weights,
$$
             C\beta^D b^{4c+s-v-2s}
                 =C\beta^D b^{-(s-v)-2(v-2c)}.                    \tag{1}
$$
Only finitely many arrow patterns occur. Bounds on sums over
the union use this finite cover, without duplicating a surviving
value in an equality. Any choices of witnesses or partition of
patterns depend on positions alone.

## 2. Two nearby labels

Consider a two-cycle. Suppose its two spatial coordinates $y,z$
taken together are away from a grid pair (at least one coordinate
far from a multiple of $b$), and away from the corresponding
coordinate pairs of every other cycle. Use distance $10(s+1)P$
in these exclusions. Failure of either condition loses two
powers of $b$ in (1): it restricts two independent coordinates
of the first position of a cycle to polynomially many choices.
The same loss permits exclusion of $x,t$ **both** within
$10(s+1)P$ of grid coordinates. In particular each member
has at least one of its final two runs of length $P$.
These final $x,t$ bonds are off grid lines. Other cycles use
no such bonds, since their $x,t$ runs are at their own $y,z$.
All assertions about exclusive segments allow removal of the
bounded number of local neighborhoods. Assume for now there
are no noncycle labels.

Call two endpoints close along their paths if they are in the
same cell and, after their common initial path, the sum of the
remaining two lengths is at most $100P$. This condition is
on the prescribed paths including any coincident bonds, before
any integration. A two-cycle satisfying the exclusions must
be close along its paths or give a negligible reading:

* In different cells their internal paths have disjoint vertices.
  In one cell with different $y,z$ pairs the $x,t$ runs are on
  disjoint sets of bonds. Either situation gives an exclusive long
  run. From now on $y,z$ agree and the cell is common.
* If the lesser time is at most $2P$, both times are at most $3P$
  for large cutoff. The common path through $y,z$ and the shorter
  initial $x$ run leaves two lengths of sum at most $100P$, since
  the two $x$ coordinates differ by at most $2sA$.
* Otherwise both final time runs have length $P$. If the $x$
  coordinates differ, the final time run at the larger $x$
  lies beyond all $x$ coordinates reached by the other path.
  If the $x$ coordinates agree but are less than $P$, the first
  time runs are at the same $x$ coordinate zero and have lengths
  differing by at most $2sA$. The remaining lengths after the
  common prefix again suffice. If the common $x$ is at least
  $P$ and times differ, the two final $x$ runs have length $P$
  at distinct positive times, different also from the initial
  zero time. Otherwise the endpoints coincide.

In particular if one further excludes any single coordinate
within $10(s+1)P$ of a cell face, at cost $C\beta^D/b$ in (1),
only exact coincidences survive. At such a pair one may replace
a whole segment in its last time run by fresh Haar and obtain
the inverse color metric times the dot of the two untransported
vectors divided by three. The entire common path has disappeared.
This is a projection of the two slots, valid even in a tensor
containing other labels and local coefficients.

## 3. One distinguished endpoint with no close clover

Suppose there is one distinguished transported adjoint, and all
other endpoints are explicit clovers. No other open color or
nonlocal transport is present except $h(W)$. Additional scalar
factors and the local adjoint can be gauge covariant local
polynomials of §1 of the segment estimate, including contracted
spinors. The adjoint transforms at the distinguished site,
and all scalar factors are invariant. If necessary keep the
covariant sum of local terms before using this symmetry.
When the distinguished label has no explicit clover close along
its path, the weighted bound improves to
$$
                              C\beta^D b^{-2} .                     \tag{2}
$$
The restriction here may include any further bounded scalar
position weights. Terms with $(s-v)+2(v-2c)\ge2$ already satisfy
(2). With only two-cycles it follows from §2 and its two-power
exclusions.

It remains to examine two-cycles and one additional label. The
one-power exclusions of §2 can now all be made, since the
noncycle already costs a power in (1). Keep every cycle anchor
far from every cell face. Also discard placements where the
extra position is within $C_s P$ of any cycle anchor: after
choosing the anchors this changes its $C b(1+A)^4$ bound to
$C_s P^4$. Take $C_s$ larger than $100(s+1)$.
If the additional arrow points to a cycle, the extra position is
coordinatewise at most that anchor plus $C_s A$. Its path cannot
use any of the final two long runs near that anchor, since
monotonicity would also bound the extra position from below by
the anchor minus $2P+2sA$ in every coordinate. If the extra
path meets a final run near **another** cycle, choose first the
target cycle of its arrow and then the extra position. The
other anchor has two coordinates $y,z$ restricted to a
polynomial number of choices by that path's $x,t$ runs.
This costs two further powers. The same count works for every
cycle if the additional arrow points to the grid. Thus every
cycle can again be reduced by §2 to an exact coincidence and
a projected pair. If the distinguished endpoint was on a cycle
this contradicts its restriction.

Otherwise all projected pairs are now invariant scalar factors.
Only the extra adjoint path remains. Inside its cell it uses
grid bonds only on the initial straight run. For every other
observed edge replace a long interior segment by Haar outside
the local patches. If the initial run uses an observed edge,
the unused terminal portion of that edge also supplies such
a segment unless the run stops within $C_s P$ of its far end.
In the latter case no reduction of this observed edge is needed.
In fact, after removing all other observed arguments by Haar,
if only this one argument remains, gauge rotation at its terminal
vertex averages it to Haar exactly. The terminal vertex is
different from the distinguished corner. The transported
adjoint is invariant under that rotation, and all projected
scalar factors are invariant. Finally rotation at the distinguished
corner kills a single adjoint. This also treats an empty path at
a root. The underlying law is gauge invariant with its original
spin signs. Finite-range replacements used for estimates can be
undone before the symmetry step, or kept as covariant polynomials.
All errors are negligible at the required power. This proves (2).

## 4. Consequence with no extra insertion

Use $k$ equation, $l$ ordinary and $n$ clover labels of the
[physical prescription (1)](overlap_edge_target_dec23.md).
The full equation subtraction and field order give zero if
$k>l$. Otherwise choose the distinct partners of the equations
in the ordinary list. Each pair costs an unrestricted $a^4$
sum at a common site, with spin factor $-C^{-1}$, inverse
color metric and the partner permutation sign. The paths and
seam signs cancel. With $p=l-k$ remaining gluinos and $s=p+n$,
(1) has the extra factor $a^{p/2}$. Every positive surplus is
therefore negligible, as is every clover pattern with a loss
in (1). This uses the actual massive contraction on the
unmatched rows.

Only $k=l$ and an even number of clovers can remain. The
two-cycles reduce to exact coincidences by §2 and can be
summed over unordered perfect matchings without overcounting:
in the retained placements different pairs have separated
$y,z$ and hence a unique assignment. Conversely one may
restore all identified positions in each projected product.
Excluded placements cost $C\beta^D/b$ by the same counts
now on the free pair positions alone. Every projected clover
pair is an invariant scalar of
[clovers (3)](overlap_edge_clovers_dec23.md) at offset zero.
All $W$ arguments can be averaged against independent Haar by
long free segments in them, with just the bounded number of
local patches to avoid. Apply that clover estimate and
Riemann summation. Write $\mathcal J(\Phi)$ for the resulting
functional. For each mixed permutation $\pi$ its sign is
$(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ in addition to the
minus in each mixed entry. Multiply by the clover entries
$K(p,q;0)$ times the inverse color metric for each matching.
Evaluate the test on the identified arguments, integrate one
Lebesgue four-volume per pair and sum. Zero labels give the
empty product. With $K$ now denoting the full tested insertion,
$$
 \boxed{\displaystyle
      \left|\langle h(W)K\rangle_m-
                   \left(\int h\,dg\right)\mathcal J(\Phi)\right|
                 \le o(1)\|h\|_\infty\|\Phi\|_{C^M}.}              \tag{3}
$$
Brackets include ordered Berezin integration divided by $Z_m$.
The formula is for the stated bare interval and specific probe
paths. It gives no separated interaction or massless surplus
estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
