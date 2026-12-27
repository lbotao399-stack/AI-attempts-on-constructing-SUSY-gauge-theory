# Projection of six-run curvature pairs among measured paths and microscopic current hits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E16.2, with E13.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **90fea1775eabfbdaac46c0332da21eeb9945d029**.

Use the fitted massless SU(2) adjoint Majorana half-overlap,
periodic links, spin antiperiodic in all four directions,
zero angle, trivial imposed center, prescribed collar and
Majorana orientation. Keep the full component sum with
its saturations, one vacuum denominator and the original
physical calibration. Assume the hypotheses of the cited
adjoint estimates, including their inputs from the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, 116.5 and 118–120, in particular the substitutions of
Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Edge §2 (six runs and units)](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Graphs §1 (fixed grids)](overlap_division_graphs_dec25.md)
  **aa92b448538733531227348424686c86db543746**.
* [Rays §2 (geometry only)](overlap_radial_target_dec23.md)
  **fe62ebd99083b63c2e4155ee54bd737d0ebcec7b**.
* [Joint §1](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Table §§1–3](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Paths §§1–3](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Passage §§1–3](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Microscopic passage §§1–2](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Variation (5), (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Step (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Paired (1)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Graph (1)–(2)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Block (2)–(4)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.

The [frozen source audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/111f67bad574d68b52f3c67b11c00bfcf1bd0321/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E16-2-PR1070-independent-frozen-scope-standalone-six-run-curvature-HOLD-dec27.md)
of PR 1070 identifies the missing elementary label.
For the medium ternary digits and the use of a second
directed graph for rays I used the argument of
[/root/945_scope_review §§1, 3–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/111f67bad574d68b52f3c67b11c00bfcf1bd0321/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E16-2-extra-path-table-power-geometry-dec27.md),
blob **2a878eca9af1e5b53ad209c0d4631ac644058ffe**, on that draft branch.
We give the estimates below including the new two-cycles
with *two* weight-two endpoints at arbitrarily small separation.
That case has no positive counting power in the old argument.

## 1. Rows and conclusion at fixed resolutions

Use the period $d$, microscopic spacing $a=a_N$, $y=x_N$,
$\beta\asymp y$ and fixed retained output level $s$ of
Variation. Use the measured graph $W$ of Graph, the
history $A$ from $s$ through zero and all the output slots.
Use actual bonds in a common fundamental cube of the grids,
including fixed polygons with the lift conventions of Joint.
We take any finite set of fixed positive ternary widths
$u=3^j/32\le d/32$ with the original half-open cells.
We allow the following paths from corner or anchor to site,
writing the transport to the frame in the opposite direction.

* A nested tree of Block, a four-run path in order $1,2,3,4$,
  or the six runs of Edge. With cell offsets $x_1,\ldots,x_4$
  the six directions are $2,3,1,4,1,4$ with lengths
  $x_2,x_3,(x_1-P)_+,(x_4-P)_+,\min(x_1,P),\min(x_4,P)$,
  $P=\lceil\beta^{14}\rceil$.
* A signed monotone ray of Rays to a fine site $X$ from a
  fixed anchor $Y$ in physical coordinates. Use
  $m_0=\lceil a^{-1/4}\rceil$ steps of parameter length
  $\eta=1/m_0$, including the prescribed rounding and
  coordinate order within each step. Use the common compact
  lift, taking $d$ large enough to put this box with a
  positive margin inside the cube, with cuts on the largest
  grid. The remaining grid paths need only stay in their
  original cells. There are finitely many cells and anchors
  at the fixed period. The same-anchor case always uses
  the same rounding.

Here is a precise summation rule. A **free** site has one
adjoint path, an arbitrary bounded site profile and weight
$a^\alpha$. Keep the actual spin signs on odd rows. Allow
any finite number of the following occurrences.

1. An independent six-run adjoint clover $a^2 R_v F_p(v)/g$,
   in any of the six positive planes, with no spin sign.
   Call this type $Y$.
2. A current used by one equation, with weight $a^2$ as
   in Block (4). Call this type $L$. The path is that of
   the equation and the endpoint has the actual local
   clover, spin contraction and numerical coefficient
   of that current. All different labels of type $L$ have
   supports at fixed positive physical distance from one
   another. There is no such restriction on $Y$.
3. Ordinary and output occurrences of Block (4) with
   $\alpha\ge5/2$ on the paths above.

Also allow finitely many **passive** sites with weight $a^4$
and at most two paths each, with bounded site factors. These
can be the uncontracted links of a mixed equation–ordinary
entry. For this lemma we keep those sites and their factors
unchanged. A site without a path can carry a local stencil.
Weights in all three rules may have extra factors of
$O_\epsilon(a^{-\epsilon})$ for each $\epsilon>0$.
We use two bounds as in Paths §3.

* After fixing all these positions and removing the displayed
  powers, the integral of the norm on the original history
  is at most $C_\epsilon a^{-\epsilon}$, also with the adjoint
  entries replaced by any measurable factors of modulus at
  most one.
* There is an expansion at fixed positions in the signed
  microscopic coefficients of Microscopic passage, with
  cost at most $C a^{-K}$, $K$ fixed, a bounded number
  of slots and a bounded number of local windows of radii
  $o(y^5)$ at fixed first output and choices. Outside these
  windows, all explicit microscopic reads besides the
  coefficient ket are on the indicated paths and $W$.
  Each free path is linear in its adjoint matrix.

For clarity, the first bound is used for integrable multipliers
on the original history, the second for signed integration.
All deterministic profile restrictions hold before the
position sums. In particular a further arbitrary measurable
function of $(W,A)$ of norm at most one may be tested.
The bounds are verified for the currents in §7.

Up to an error at most $C a^{1/16}$ in total variation on
$(W,A)$ with the complete output, sum over **all perfect
matchings of the free labels** with the following rule.
An empty list gives the original coefficient. A pair requires
two weight-two labels, at least one of type $Y$, both paths
six-run, and the same fine site $v$. Keep one sum over $v$
in the cell intersection with both site factors and the
original $a^4$. For color entries of the two transports
use the replacement
$$
        (R_v^i)_{ac}(R_v^j)_{be}
                    \ \longmapsto\
            \tfrac13\,\Pi_{ij}(W)_{ab}\,\delta_{ce}.                \tag{1}
$$
Here $R$ denotes color alone. Leave the spin signs with
the original profiles. If the corners differ on any of
axes $3,1,4$, $\Pi=0$. Otherwise $\Pi$ is the actual
adjoint connector along axis 2 from the second corner to
the first, equal to the identity for coincident corners.
It uses only $W$. The label ordering and all coefficients
outside the displayed color entries stay in place.
There is no perfect matching of an odd list.

## 2. A shorter stretch for fixed representations

Put $H=\lceil y^5\rceil$ and $D=\lceil y^7\rceil$ in fine
units. For each prescribed $B>0$ we can integrate a single
adjoint entry on a monotone stretch of length $D$ used once,
with cost $C_B a^B$ in the signed integral. The same holds
for any fixed nontrivial irreducible matrix entry. A product
of two entries on the *same* stretch may consequently be
replaced by its Haar projection at that cost. All other
explicit factors must be fixed on the links chosen below.
The coefficient ket itself is retained throughout.

Here are the changes required in Passage. In its first row
of (1) keep at most $y^2$ additional groups, with the new
distance $H$. In §1 the large-ratio bound is
$C y^{2+\theta}(cH)^{-\lambda}=O(1)$, since
$\lambda=3-10^{-9}$ and $\theta=3-2\cdot10^{-9}$.
Below $cH$ a parent can still meet at most one group.
The hit sum and removal of radii are unchanged. In §2
the logarithm of the error (5) is at most
$-cH+O(y^2\log y)$, while the logarithmic losses in
(4) are at most $O(y^2(\log y+S_N^{3/2}))=o(H)$.
The local truncation radius $\lceil y^{1/32}\rceil$,
the first-step ranges and the noise windows are all
$o(H)$ by Step. Thus the separated derivative bound
(4), including failures, holds at this distance with
the same powers. In particular the count of groups
can increase even though the number of original slots
is fixed.

For a fixed positive integer $u$ use
$b'=\lceil400u\log(1/a)/\log y\rceil$ separated segments
on this stretch. Each uses $\lceil C_1\beta\log\beta\rceil$
bonds spaced by $d_L$ as in Passage §3. The length required,
including gaps and a fixed number of excluded windows, is
$$
 O\big((1+b')H+b' d_L C_1\beta\log\beta\big)=o(D),
$$
by the delayed bound on $d_L C_1$. A monotone subpath of
length $D$ has lifted displacement less than half the
period. Its length equals its lifted one-norm displacement.
A ball of radius $O(H)$ therefore removes only $O(H)$ steps,
including periodic images. The same argument supplies the
metric separations between the segments on increasing or
signed monotone paths. One derivative or failure per segment
suffices in (6) of Passage. The resulting power
$y^{-b'/32}\le a^{25u/2}$ absorbs the fixed slot cost in
powers of $y$. Choose $u$ after $K,B$ and the number of
site sums. No estimate on an observable reading the
selected bonds again has been used.

The two-fold adjoint representation decomposes into
the scalar, the antisymmetric part and the traceless
symmetric part, of dimensions $1,3,5$. The scalar is
the orthogonal projector onto the identity tensor,
giving $\delta_{ab}\delta_{ce}/3$ on the common stretch.
When that stretch lies in a shared suffix from a point
to the common site, all factors from that point towards
the site cancel in the projected column indices by
orthogonality. What remains in the row indices is the
product of the two prefixes with the second transposed.
The replacement is an equality up to the signed error
just proved, also when the rest of the two paths share
further bonds. Only this finite representation estimate
is needed here.

## 3. The endpoint count

In counting, suppress fixed powers of $1+y$ in upper bounds.
Fix all passive positions. Their weights sum absolutely to
a bounded number before subpower losses, also for restrictions
depending on those positions. Add their paths to the bonds
of $W$, calling the resulting set $E$. It has at most
$C(1+y)^C/a$ bonds by Paths §1. The same bound holds after
including any fixed number of other paths with positions
held fixed. We count both representatives of seam vertices
in the cube. Bond coincidence between free paths can be
checked in the ordinary cube under the stated margin
convention.

At an endpoint with path length at least $10D$, take the
stretch from $D$ to $2D$ steps back. If the endpoint is
farther than $10D$ from $E$ and every other path including
their endpoints, this is a single occurrence for §2. Drop
the tuple at arbitrary power cost after expansion, choosing
the power after the number of sums. Otherwise at every
vertex record short length, proximity within $10D$ of $E$,
or an arrow $i\to j$ recording proximity to the path of
$j\ne i$. A choice of records is a cover of this set of
tuples. Use a union bound only for estimates. There is
no multiplicity in the original integral.

Given the target path, a source of an arrow has at most
$C(1+y)^C/a$ choices by thickening the walk in fine units.
The same bound holds for a terminal record, using the
finite number of starts in the short case. Repeatedly
remove vertices without incoming arrows, including the
last vertex of a component with a terminal. Each such
removal gains $a^{\alpha_i-1}$, at least one positive
power of $a$. The remaining components are directed
cycles of lengths $l\ge2$. Dropping one arrow and
counting its source as an arbitrary root gives the
power
$$
                    \sum_i \alpha_i-4-(l-1)
                      \ \ge\ l-3.                                  \tag{2}
$$
For a cycle of grid paths, the paths are all increasing
in a common coordinate order on sites. An arrow implies
$z_i\le z_j+10D$ coordinatewise in lattice units. Going
round gives mutual distances at most $10lD$. Thus the
power improves to $\sum_i\alpha_i-4$. The only zero
case is a two-cycle of two weight-two labels. It must
contain a six-run $Y$, since two $L$ supports have a
fixed positive gap. Keep these cycles for §6.

## 4. Cycles containing a signed ray

By (2) only $l=2,3$ need attention. Distances $r$ in
this section are physical maximum distances between
the endpoints of an arrow.

**A tree in the cycle.** Consider the arrow to that tree.
For $r\le\rho=a^{3/4}$ the path within $2\rho$ of its own
endpoint has length $O(\rho/a)$ in steps by monotonicity.
Keep this arrow among those counted conditionally in (2).
The gain over (2) is a factor $\rho$. For $r>\rho$ the hit
is on a ternary run of physical place at least $c\rho$.
Indeed the entire suffix including that run has displacement
bounded by a constant times its place. In each transverse
coordinate the line lies on the corresponding ternary
mesh from the fixed grid corner. The union over places
and directions has at most $C(1+y)^C\rho^{-3}$ possible
transverse lines. Taking the approaching endpoint as
the free root in (2) gives a gain $O((a/\rho)^3)$
up to logarithmic factors. Both gains give exponent
$3/4$. For $l=2$ with two weight-two labels the ray
and tree would both use $L$, hence $r$ is bounded
below by the support gap. Use a fixed smaller $\rho$
in that case for gain $O(a^3)$. These estimates leave
at least $1/4$ of a power.

**A long approach to a ray without trees.** Select
the actual run at each arrow. Use $O(1)$ choices for
each four- or six-run path, including the possible
branches of the last two lengths. For each ray use
$O(m_0)$ choices. In any coordinate $k$ unused by all
these axial runs the equations for physical endpoints
have the form
$$
 X_{i,k}=A_{i,k}+s_{i,k}X_{i+1,k}+O(aD).                            \tag{3}
$$
Here $0\le s_{i,k}\le1$. A grid transverse coordinate
is fixed or the endpoint coordinate possibly shifted
by $aP$. A ray transverse coordinate is the rounding
of the affine coordinate at the preceding or current
tick. Thus the constants and slopes are fixed once
the runs, branches and frames are specified. If one
arrow to a ray has $r\ge R$ with $R$ larger than a
sufficiently large constant times $\eta$, then on that
arrow $1-s_{i,k}\ge cR$. Indeed the hit is within
$O(aD)$ of the run and the run is within $C\eta$ of
the corresponding point of a segment of bounded length.
This holds also with a fixed positive $R$ for large $N$.

Compose (3) around the cycle. The slope deficit is
at least $cR$ in each of at least $4-l$ coordinates.
The arbitrary root in (2) is confined in each of them
to an interval of length $O(aD/R)$. After counting
run choices the gain in (2) is at least the following
exponent, for $R=c_0 a^\gamma$ up to fixed factors,
where $n_{\rm ray}$ counts the rays.
$$
                   (4-l)(1-\gamma)-n_{\rm ray}/4 .                 \tag{4}
$$
We use a union over run choices for the root restriction
only. The other endpoints can then use the original
conditional walk bound. Thus an unrestricted coordinate
along a chosen run is never counted twice in this estimate.

For $l=3$ use $R=a^{1/16}$. Equation (4) gives at least
$3/16$. If all arrows to rays are shorter, then *all*
endpoint distances are $O(R)$. In fact each displacement
$X_i-X_{i+1}$ on an arrow to an increasing grid has its
positive part bounded by $10aD$ in each coordinate,
and the sum of all displacements is zero. Keeping two
arrows in (2) and restricting each to the part of its
target within $O(R)$ of its endpoint gains $R^2$, giving
exponent at least $1/8$.

For $l=2$ use $R=C_0\eta$ with $C_0$ sufficiently large.
With one ray, (4) gives $5/4$ and hence final exponent
at least $1/4$. With two rays it gives one, enough if
one weight is at least $5/2$. Two rays of weight two
both come from different $L$ labels and are separated.
Use fixed $R$ below that gap for exponent $3/2$ in (4).
These estimates leave only near two-cycles without a tree,
with $r<C_0\eta$.

## 5. Near ray pairs and simultaneous failures

Fix either ray endpoint $X$ as root. Given its path,
the other endpoint has at most
$C(1+y)^C(1+\eta/a)$ choices by the near arrow.
The worst power now is $-3/4$, attained for one ray
from a current and one six-run curvature. For two rays
the worst is $-1/4$, since separation excludes two $L$
labels. An incoming tree of descendants in the directed
graph already pays at least one power, giving positive
net exponent. It remains to count the bare near cycles.

**Ray and grid.** If fewer than two coordinates of
$X-Y$ exceed $a^{1/2}$ in modulus, the root is confined
in at least three coordinates, a gain of $a^{3/2}$.
Otherwise choose one of the two axes for a run and
the other for a transverse coordinate. In the middle
third of the ticks there are at least $m_0/4$ such
runs, each of length at least
$\eta a^{1/2}/a-2>D$ eventually. Their transverse
coordinates are all distinct by the same lower bound
on the differences before rounding. The competing
four- or six-run path can use bonds of at most six
of these lines. This reasoning allows that competing
endpoint to depend arbitrarily on $X$. Monotonicity
within a single ray precludes repeated bonds.

**Two rays.** At equal anchors in each coordinate
the endpoints lie on the same side of the rounded
anchor or on opposite sides. In the first case
the reciprocal arrows imply a difference at most
$10D$ in fine units. In the second both coordinates
are within $10D$ of the anchor coordinate. Thus
the endpoints are within $20D$ of one another,
leaving at least the power $1/2$.

At different fixed anchors $Y,Y'$ take a tick nearest
the midpoint of the first ray. Outside a tube of
radius $C\eta$ about the line through the anchors,
there is a run of length at least $c\eta^2/a>D$
there, disjoint from the other ray. To verify this,
all points on the chosen tick are within $C_1\eta$
of $(X+Y)/2$. The second ray is within $C_2\eta$
of the segment $[Y',X]$, since its endpoint is
within $C_0\eta$ of $X$. If these sets meet,
the exterior product of $(X+Y)/2-X$ and $Y'-X$
has norm $O(\eta)$, by the bounded lengths.
Its norm equals half the fixed anchor distance
times the distance from $X$ to the anchor line.
Outside the enlarged tube the first ray has at least
one displacement of order $\eta$ or greater, which
gives the length assertion on that tick. The tube
itself costs root volume $O(\eta^3)$, more than
required for two rays.

**Other components.** The remaining candidate runs
in either case give arbitrary-power erasure by §2
as soon as one is free of all outside reads. To
bound the simultaneous failures we use *actual bond
coincidence* with outside paths. Fix such an outside
set of at most $C(1+y)^C/a$ bonds. For each middle
tick, each axis and each outside bond, sharing the
bond fixes all three transverse coordinates of the
rounded ray line. Their affine slopes in $X$ are
at least $1/4$. Each restricts the root to $O(1)$
fine coordinates on its axis. The other coordinate
has $O(1/a)$ choices. A union over bonds and ticks
costs a fraction at most
$$
             C(1+y)^C a^3 m_0/a
                        \le C'(1+y)^{C'}a^{7/4}                   \tag{5}
$$
of the unrestricted root count. The conditional
near-arrow count for its partner still applies.
We only need one shared bond as witness to failure.
The local windows are handled inside §2.

For each of these bare cycles record either the
fixed cost of the preceding exceptional cases,
a hit on $E$, or a hit on a different component
of the first directed graph. Draw a second arrow
only in the last case. Each such arrow gains (5)
conditional on the target component. The terminal
components, including those of the first graph
already bounded, impose no restrictions on the
other positions in their counting bounds. Sum
vertices without incoming second arrows first.
On a second-graph cycle of length $k\ge2$ drop
one second arrow. The power left after paying
the worst deficits is at least
$$
              \tfrac74(k-1)-\tfrac34 k=k-\tfrac74
                                                \ \ge\ \tfrac14 .
$$
This proves the bound jointly for any number of
near pairs. In particular two reciprocal failures
are never estimated by multiplying independent
exception probabilities.

## 6. Two grid endpoints of weight two

Apart from configurations of cost
$O_\epsilon(a^{1/8-\epsilon})$ and terms erased in the
signed integral, §§3–5 leave only disjoint two-cycles of
grid endpoints. Each contains a $Y$. There are no attached
descendants. The endpoints in each pair differ by at most
$20D$ in fine units and are in a bounded box. Choose either
one as root. Their weight $a^4$ pays the arbitrary root
and all choices of the offset up to a polynomial in $1+y$.
Consequently any loss of a positive fraction of root volume
by a power estimate can be counted with the other pairs
held fixed. All the bounds below on exceptional fractions
are relative to the full $O(a^{-4})$ root count. They
apply also when supports are cut down.

Remove roots within $100P$ in fine units of any coordinate
face of the fixed grids. The cost is $O(aP)$ up to fixed
factors. In particular every six-run endpoint now has
both final runs of length $P$. Different pairs with any
two endpoints within $100P$ of one another cost
$O((aP)^4)$ up to the offset count. Outside those
exceptions a pairing by close endpoints is unique.
For the following tests all other pairs and the passive
sites are fixed. Their paths together with $W$ are
called outside bonds. There are $O((1+y)^C/a)$ of them.
For a straight axis line whose three transverse coordinates
are the three corresponding root coordinates plus fixed
shifts, sharing any outside bond costs a fraction
$O((1+y)^C a^2)$, by counting its transverse triple.
We can fix the offset of the two endpoints before this
count. Their bounded number of frames and polynomial
number of offsets are included in the constants and
powers of $1+y$.

**Six runs against four.** The penultimate first-axis
run on the six-run path lies at the endpoint time
minus $P$. The first-axis run on the four-run path is
at a corner time. They cannot share bonds outside the
discarded layers. Use the preceding transverse triple
bound and §2 on the penultimate run.

**Six runs against a tree.** Choose the tree endpoint
as root. Take ternary places between $D$ and $a^{-1/4}$
in fine units. For the $J$ such places, the $4J$ digits
range freely in the full cell. Read places from largest
to smallest and axes in the prescribed tree order.
List the axes of positive digits, coalescing consecutive
equal axes. For at most six blocks there are at most
five places with two or more positive axes. Equivalently
one may prescribe the at most six block axes and the
locations of the at most five transitions in the ordered
digit positions. Then each nontransition place has at
most three choices of digits and each transition place
at most $3^4$. The fraction of roots with at most six
blocks is bounded by
$$
          C(1+J)^C 3^{-3J}
                        \le C'(1+y)^{C'} a^{3/4}.                 \tag{6}
$$
An empty word is included. For more blocks a full block
shares no bond with the six-run path. Otherwise choose
one point inside a shared bond per block. The strictly
ordered points on the tree are coordinatewise increasing
in the weak sense and distinct, hence must also occur
in this order on the other increasing path. Consecutive
points require different runs there, impossible with
six runs. The unmatched tree block contains a run of
length at least $D$.

The transverse coordinate of a tree line at a selected
place is the corresponding endpoint coordinate truncated
at that place or the next larger one, in cell units.
A prescribed transverse triple therefore confines three
root coordinates to intervals of at most $3a^{-1/4}+3$
fine sites each. Taking the union over these runs and
the outside bonds costs at most
$C(1+y)^C a^{-1}(a^{3/4})^3$. Use §2 on the unmatched
run. This argument does not require the two endpoints
to agree.

**Six runs against six, unequal sites.** If any of
the first three endpoint coordinates differ, the final
fourth-axis line of the first path differs from the
other final line. It also differs from the other
earlier fourth-axis line since the latter has its
first coordinate shifted by $-P$ and $20D<P$.
If only the times differ, the penultimate first-axis
lines differ, and the other earlier first-axis line
is at a corner time. Either test has the transverse
triple bound and gives a single occurrence for §2.

**Six runs against six, equal sites.** The last two
runs coincide exactly. Use the final fourth-axis line,
with the transverse triple bound, now for the common
projection of §2. The remaining row matrix is the
product of the two prefixes with the second transposed.
Cancel any further common suffix. The reduced paths
to the shifted endpoint have order $2,3,1,4$ and
shift $-P$ on the first and fourth coordinates. If
the last unequal corner coordinate is axis 2 the
answer is precisely the connector of (1). Equal
corners give the identity.

If the last unequal coordinate is later, the
uncanceled line on it has length at least $c/a$
by the fixed grids, and its transverse coordinate
on axis 2 is the endpoint coordinate on axis 2.
The two paths approach the shifted endpoint from
below in each coordinate. The unequal runs on the
same line thus leave their interval between the
corners, traversed once after cancellation. All
earlier runs have different axes. To leave no
unshared stretch of $D$ on this interval takes
at least $c'/(aD)$ distinct outside bonds by
disjoint subdivision. Lines for different axis-2
coordinates use disjoint bonds. Thus at most
$C(1+y)^C D$ values of that coordinate can fail,
a fraction $O(a(1+y)^C D)$. On all other lines
use §2 once more. This gives zero at leading
order, as required for $\Pi=0$.

## 7. Summation and verification of the two input bounds

First apply the single-occurrence erasures on configurations
where they are available. All selections for the counts
above depend on positions. For the signed integrals choose
the actual links after resolving the local windows in each
expanded term. With $n$ free and passive sums in total one
can request exponent $B>K+4n+2$ before paying any numerical
cost. After each Haar replacement the remaining signed
coefficient has the same microscopic slots and windows.
Extra products of prefixes use subsets of the original
bonds, and surviving straight connectors are in $W$.
Thus projections can be applied successively on the
same measure by telescoping. Only the images on the
common arguments are added. The proof gives no observation
of the chosen links.

The counting exceptions are bounded by the first input
before expanding any untouched current. A fixed number
of omitted polylogarithmic factors and the subpower losses
are absorbed in the difference between $1/8$ and $1/16$.
To finish, release the restrictions on each projected
sum. For a prescribed perfect matching the roots already
pay their volume and different roots within $100P$,
including collisions of three or more original labels,
cost the exception bound of §6. Equal endpoints in a
pair cannot have an isolated terminal stretch. On good
tuples their matching is unique. The boundary and line
exceptions used for the projection have the same absolute
bounds in the projected sum. All its matrices are bounded.
This proves (1) with the stated error and with no factorial
multiplicity for a fixed matching.

For the application, freeze all free and passive sites,
resolve spin and color, and use the finite source expansion
Block (2). An untouched current in the occupied coefficient
is a summed row. Each current used by an output has the
entry $e_i$ in Paired. Each occurrence of an ordinary
row in the ket gives one extra fixed microscopic coordinate.
Paired (1) controls the product in variation on the original
history, even after changing explicit path factors to
bounded matrices. The remaining local factors have
the pointwise envelopes of Block (4), Variation (7)
and compactness of the clover with $g^{-1}=O(\sqrt y)$.
The current that supplied an $L$ no longer occurs in
the ket or the external list. A passive factor from a
mixed elementary contact carries $a^4$ with a bounded
profile. These are precisely the first input bounds.
For the second, expand the remaining current rows and
output contacts at their own sites as in Block §3.
The list length is fixed and the number of site terms
is polynomial in $1/a$. Clover stencils have fixed
radius. The first column in every output factor at
fixed first output and choices uses only its first-step
window, whose radius is below every fixed power of $y$
eventually by Variation §5 and Step (3). Later columns
use only the conditioned data. Thus the two bounds
apply to these terms on the original history. The
actual proof uses neither an absolute site sum of a
current on the exceptional set nor an inverse at a
fixed gauge configuration.

The assertion uses fixed positive widths and the
indicated powers per site. A tree coefficient concentrated
at a single shrinking root need not have these powers.
The argument also leaves a local equation with a current
and no transport outside the free-site list. Neither
case is included by a density claim.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
