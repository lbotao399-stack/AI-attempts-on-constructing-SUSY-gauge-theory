# Isolating one adjoint endpoint among six-run paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the actual six-run probes](overlap_repeated_target_dec23.md)
and [the conditional segment replacement in §§1–3](overlap_edge_segments_dec23.md),
blob **97a5ab0a428f984804c0842189a3842f7e1ee469**.
All distances here are in fine steps.

## 1. The endpoint estimate

Allow a fixed number of adjoint transports $R_y$ with the
[ordered runs in §2](overlap_edge_target_dec23.md), including
repetitions and fixed additional transports of this same form.
Allow $h(W)$ of modulus at most one on a fixed finite set of
straight grid products. Multiply entries by any of the local
coefficients allowed in the segment estimate. Thus there are
boundedly many neighborhoods of radius at most $\lceil\beta^6\rceil$
outside of which those coefficients use no links, with the
stated bounds on their integrated size. One can first localize
the actual kernel and its derivatives and the remaining
propagators as in that estimate, with negligible total error.
Keep arbitrary deterministic position masks of modulus at most
one. Put $P=\lceil\beta^{14}\rceil$ as in the paths.

If one adjoint endpoint is at maximum distance greater than
$100P$ from every grid vertex and **every other endpoint**,
the integrated reading is bounded, uniformly at fixed positions, by
$$
                         C\beta^D e^{-c\beta^2}.                    \tag{1}
$$
The other endpoints include all fixed transports. They need
not include any interior points of a path or grid edge.
For example an endpoint on the middle of another transport
is covered by (1) if it obeys the stated distance conditions.
The earlier [position bound (1)](overlap_edge_placements_dec23.md)
would allow $O(b)$ possible positions near one such path.
That cost would exhaust the gain for a one-hit breaking.

## 2. Two sets of cuts

A path with cell coordinates $x,y,z,t$ has an initial part
in coordinate order $y,z,x,t$ ending at
$((x-P)_+,y,z,(t-P)_+)$. Its remaining portion of length at
most $2P$ uses $x,t$ in that order. The initial parts in each
cell are paths in a rooted tree. Indeed at every nonroot site
in such a part decrement the last nonzero coordinate in the
stated order. This recovers the unique predecessor. Include
the positive grid edges from the corner as axis paths in this
tree, with their far endpoints treated as leaves. Positive
bonds in this tree belong to no other cell's tree, as their
origins belong to this cell. The depth is the sum of the
four cell coordinates along the tree, with the far grid
leaf at depth $b$.

For the indicated endpoint denote its full path length by $r$,
equal to the sum of its cell coordinates. It exceeds $100P$.
Use the part of its path at depths from $r-10P$ to $r-8P$.
No remaining portion of **another** path can meet this part,
since its own endpoint would be within $12P$. We can choose
a straight segment of length at least $cP$ in this interval
on which all usages are by the entire product and no local
coefficient uses a bond. Indeed split at the finitely many
turns, branch points and ends of the fixed list of paths,
and excise the local neighborhoods. The excised length on
each straight interval is at most $C\lceil\beta^6\rceil$.
Call this segment the incoming cut.

Every path other than the designated path which uses this
cut continues in the tree through depth $r+8P$. Otherwise
its endpoint is within $10P+18P+2P$ of the designated endpoint,
or a grid leaf is within $10P+18P$. Both alternatives are
excluded. Consider only the descendants of the cut on those
continuing paths. Between depths $r+4P$ and $r+8P$ they
are within $28P$ of the designated endpoint. Consequently
no final portion of any other path can enter there. The
designated path itself ends at depth $r$ in the sense that
its total sum of coordinates there is $r$, even if its final
steps leave the tree.

Choose a depth interval of length at least $c'P$ in this
second band, simultaneously avoiding the turns, branch
depths and local neighborhoods on all these continuing
paths. The same finite count of forbidden cuts works on
the depth axis, since on each run the depth increases by
one per step. The straight segments there are identical
or bond-disjoint. Treat the distinct ones as candidate
outgoing cuts. Every path using an outgoing cut uses the incoming
cut by uniqueness of the predecessor. Every other path
using the incoming cut uses exactly one outgoing cut.
This includes the observed grid arguments. If there are
no continuing paths no outgoing cuts are needed.

For explicit separation, if there are $l>0$ distinct candidate
segments, divide their common depth interval into $2l+1$ equal
parts up to one step. Number the candidates in any deterministic
order. On candidate $j$ retain only part $2j$, for $1\le j\le l$.
Every retained length and every gap between the retained depth
intervals is at least $c_l P$. The depth is the sum of the
coordinates in a common cell, hence a difference of depths
bounds the graph distance from below. The same bound holds
between the two depth bands. These cells have width $b<N/2$
in every direction, including the terminal leaves, so the
periodic metric does not shorten the distances within one
cell. The shortened cuts have the same incidence on every
carrier. In particular two long parallel outgoing runs just
one row apart use separate **depth** intervals. Their selected
bonds cannot share a plaquette and are farther than $\beta^6$
from one another for large cutoff. No distance from a cell
face is required.

## 3. The Haar contraction

Replace all cuts in the insertion by independent Haar
products by segments §3. Their lengths exceed $\beta^{10}$
eventually and the full original weight stays in the integral.
More precisely telescope the readings in any fixed order,
with the first $j$ cuts already replaced in the insertion.
For the next comparison hold their fresh arguments fixed.
All other unreplaced products use only the exterior of
the selected bonds of this next cut. One application of
segments §§2–3 bounds the difference uniformly in the fresh
arguments. Integrate them and sum the fixed number of errors.
This uses conditional comparisons one cut at a time. No
independence of the actual link products is assumed.
Condition on everything except the fresh variables. For a
given outgoing cut the paths using it have one common prefix
through that cut. This uses uniqueness in the initial tree,
including for the grid. Absorb the product preceding each
outgoing cut into its fresh variable by left invariance.
For inverse traversals this changes the inverse of the
same product. The transformed variables are still independent
Haar conditional on the incoming cut. All occurrences of
that incoming variable except the designated one have thereby
disappeared, also inside the bounded function $h$. No other
coefficient uses it. Its only remaining occurrence is in
the adjoint, whose Haar mean is zero. Adding the replacement
errors proves (1). The argument allows shared long segments
before an endpoint and short intersections after branching.
It does not assume the complete six-run paths form a tree.

## 4. Placement consequence

On every fixed physical support, join moving endpoints of
mutual maximum distance at most $100P$. Treat a component
within that distance of a grid vertex or a fixed endpoint
as attached. In a component of $n$ moving sites, each
position after its first has $C_n P^4$ choices once a
spanning tree and an order are chosen. For an attached
component even the first has polynomially many choices
since only boundedly many grid vertices lie in the support
and its fixed enlargement. For any unattached component
the first costs at most $C a^{-4}$ and $n\ge2$ by (1), up
to negligible integrated errors. For weights $a^{w_i}$,
one per moving endpoint, the position and weight cost
apart from powers of $\beta$ is therefore
$$
 \begin{cases}
 a^{\sum_{i\ {\rm in\ component}}w_i},&\text{attached},\\
 a^{\sum_{i\ {\rm in\ component}}w_i-4},&\text{unattached}.
 \end{cases}                                                       \tag{2}
$$
These bounds concern sums of absolute values **after**
integration at each placement. The negligible errors in (1)
survive all fixed-degree counts and dilations because
$\log N\le C\beta$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
