# Tilted measured cells represented by actual ray and polygon tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Graph §§1–4, (1)](overlap_joint_covariance_graph_dec27.md)
  **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**.
* [Polygon geometry §§1–2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Rays and graph conventions](overlap_radial_target_dec23.md)
  **fe62ebd99083b63c2e4155ee54bd737d0ebcec7b**.
* [Path prescriptions §1](overlap_division_graphs_dec25.md)
  **aa92b448538733531227348424686c86db543746**.
* [Target grid §§1–2](overlap_folded_means_dec24.md)
  **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
* [Profiles (2)](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Mixed entries §§1–4, (1)–(6)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Table §§1–4, (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Measured limits §§1–3](overlap_spectrum_limits_dec25.md)
  **2f19428dc3e6a3ba6589a983ed6b1277fa321221**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Grid halves §§1–4, (3)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.

## 1. Displacing the fixed-width rows

Use one system as in Graph. We prove that the
rigidly transported **limiting** mixed entries
of Table §1 have realizations by the same
physical tests of Fixed limit §1. This includes
arbitrary joint Borel multipliers on the fixed
graph. This note treats the mean part of the
ordinary rows, with the corrected equations.
The shared ordinary noise is treated separately.

Take the widths $u=3^k/32$ in physical units,
$k$ a fixed integer. Use the common ternary
grids, four runs and six runs of Target grid
§1 with the periodic signs of Fixed limit.
Only their path definitions enter from the older
test. At microscopic spacing $a$, with $D$
the massless overlap and $\lambda$ the Majorana
letter, the ordinary and equation factors for
a row $v$ are
$$
                a^{1/2}v^T\lambda,\qquad
                a^{-1/2}v^T D\lambda .
$$
For site $z$ over a cell of corner $X$ the
column is $v(z)=a^2 R_{X,z}^T f(az)$ with
$R_{X,z}$ the signed transport to $X$.
For a term of Profiles (2), include the
weight $w_{h,X}/u^2$ in $f$, where $h=u/a$.
Indeed $a^2/u^2=h^{-2}$. Constant profiles on
actual tree cells give the two prescribed
units of Mixed entries (1) without noise.
Every linear combination of equations uses
the joint quadratic subtraction there, including
its cross terms.

Carry the profiles, cells, corners, ordered axes,
path types and labels by one rigid displacement
of the system. We use a proper rotation and
translation, with the spin action in the
profiles understood. For the reflected system
use the actual reflected rules of Grid halves
as in Offsets. In the calculations below all
geometric comparisons refer to the **transported**
axes of the cells. Work on a common compact lift
inside the seams. A change of lift acts on each
row by its specified spin transition, so the
calculation is in that same trivialization.

For a pair $i,j$ of equation and ordinary
occurrences respectively, on their cell
intersection write $Q_{ij}$ for transport
from the ordinary corner to the equation corner
in Table §1, or zero in that table. Use the
transported graph of Graph §3. The mixed entry
in left source order is to be
$$
        \int_{\text{intersection}}
           f_i(x)^T C^{-1} Q_{ij} f_j(x)\,d^4x ,                   \tag{1}
$$
where $C$ is the original spin charge matrix,
and color and spin operations commute. Sum over
the prescribed cell terms for general rows.
In particular a rotated connector is evaluated
on the same graph as a rotated measured link
used elsewhere. Replacing connectors by their
independent means would change (1) beside
gauge observations.

## 2. A common refinement and actual rows

At integer $l$ take the transported ternary
cells of side $v_l=3^{-l}/32$. Every given
positive width eventually tiles by them.
Call a small cell $A$. For each $A$ use the
following classes of occurrences on it.

* There is one class for the tree.
* For four runs use the oriented supporting line
  through $X$ in the first axis, with a different
  class for each distinct line.
* For six runs use the supporting line through
  $X$ in the second axis, with a different class
  for each line. Keep these classes separate
  from both previous types.

An index for the construction is the small cell
and its class. These possibilities are countable
for the whole system and all $l$, since the
corners come from the countably many grids.
At each index fix a ray anchor in the **interior**
of $A$, distinct across all indices including
different $l$. They can be chosen successively
outside the countable grid vertex sets. Thus
for any finite fixed list of the other physical
rays every one of their anchors differs from
all the ones used here for all sufficiently
large $l$. No positive lower bound uniform
in $l$ is needed. The choices precede any
given word or exterior test.

At fixed $l$ use Graph (1) with a common
$0<\epsilon_l<v_l^2$ in the fixed units. We
use the following actual polygon products,
with the endpoint displacements of that rule
applied before the rigid motion. The integration
domains of (1) remain the true displaced cells.

* For a tree use the lower corner of $A$ as
  intermediate vertex. From it to the original
  corner $X$ take the inverse of the prescribed
  descending path. This path is a finite sequence
  of grid runs at the indicated refinement.
* For a straight class take the point of its
  line at the longitudinal lower coordinate of
  $A$. From this vertex to $X$ take the straight
  interval. The vertex lies in the closure of
  each corresponding original cell.
* For each index join its ray anchor to its
  intermediate vertex by a single polygon segment.
  Use this **same** initial segment for every
  occurrence of that index. These paths lie in
  the original closed cells up to the displacement
  in Graph (1) and the vanishing rounding
  enlargement. In particular the intermediate
  vertex and the anchor both lie there, and
  the cell is convex.

Let $L_{i,A}$ denote the resulting adjoint
transport from the anchor to the corner for
occurrence $i$. It is a product of actual
fundamental polygon readings in the adjoint.
For the ray inside $A$ use the physical ray of
Polygon geometry §2, from the site to that
anchor, with spin and color data
$$
                         L_{i,A}^T f_i(x) .                         \tag{2}
$$
Use the column only on $A$. Equivalently, use
the finitely many deterministic spin and color
coordinates of this ray profile with the bounded
graph coefficients in (2). Thus these are tests
of Fixed limit, with the equation self subtraction
polarized on **all** coordinates. The initial
segment need not be independent Haar or
independent of any other observation.

## 3. The cancellation on the same graph

**Proposition.** Take first the two selected
limits of Fixed limit and Volume on the fixed
finite ray and polygon expressions above, then
let $l$ increase. They realize (1) jointly,
with zero entries against the other families
as prescribed by Table. Every fixed joint
coefficient converges in variation on the
named measured graph. For profiles which are
not smooth at the faces we specify the smooth
approximation below.

At each fixed $l$ consider first smooth ray
profiles supported in the small cells.
By the equal-anchor rule of Table the only
mixed entries between these expressions
are at the same index. Entries with different
small cells already have disjoint positions.
Within an index the mixed integrand has
color matrix
$$
                          L_{i,A}L_{j,A}^T .                        \tag{3}
$$
The initial segment from the anchor cancels
by orthogonality. For trees the two original
cells containing $A$ are nested. The path
down from the larger corner to the corner
of $A$ factors through the smaller corner,
by descending ternary places. Thus (3) is
exactly the connector in (1) in the specified
order. For the two straight rules the product
of the two intervals through the intermediate
vertex is the interval between the corners
by cancellation and subdivision. A zero-length
connector is the identity. For each type,
different classes give zero by the ray
rule. This recovers all cases including the
zero entries between the two straight types.

The equalities in the last paragraph hold
as identities of the polygon group products,
before performing their Haar integrations.
For a vertical subdivided interval all its
successive displaced grid vertices are still
ordered for large $l$, since $2\epsilon_l<v_l$.
Horizontal vertices of one grid time move
together. Hence the composition in (3) really
gives the coarser interval, also in Graph (1).
For comparisons with the other fixed polygon
vertices, first cancel the extra segments in
(3). What remains of the grid uses only the
**original fixed** widths and their actual
subdivision. Graph §2 applies to this fixed
list once $l$ is large enough. No lower bound
on the distance of a fixed real endpoint
from the changing refinement has been used.
Fixed true ray labels are eventually disjoint
in anchor from the extra rays by §2. The
local columns and the shrinking trees have
zero mixed entries against them by Table.
There is no measured ordinary surplus in
this limit by Fixed limit §3.

## 4. Profiles, word order and the limiting assertion

Use the following smooth version of the
restriction in (2). At distance less than
$2v_l^2$ from a small cell face allow a
smooth cutoff between zero and one, vanishing
in a neighborhood of the face and equal to
one outside these strips. In the interior
use a convolution of the profile at radius
less than $v_l^2/4$, turning the cutoff off
within $v_l^2$ of the faces. Apply the cutoff
**after** convolution, with the profile first
extended by zero outside its original cell.
The profile in a fixed original cell is bounded
and Lipschitz there. Its convolution error
where the cutoff is nonzero is bounded by
$C v_l^2$. In any fixed original cell the
volume of the union of strips is at most
$$
    (u/v_l)^4\,16v_l^2 v_l^3 =16u^4 v_l.                            \tag{4}
$$
Consequently the total absolute error in each
integrated pair of (1) is at most $C v_l$
for the original bounded profile list.
This bound is uniform in all graph values
by orthogonality. Derivatives of the cutoffs
need only be finite at each fixed $l$.
The same calculation for smooth compact
profiles with cellwise restrictions applies
to their rotated pullbacks. Every test in a
compact positive half keeps its margin for
all large $l$ when the full cells lie there.

At each fixed $l$ these are finite sums of
admitted words with a common list of new
labels, auxiliary here only in the ordinary
sense of extra physical ray tests. They are
not readings of the integration history.
The limit in each left-source coefficient
is the coefficient of the exponential of
the mixed form of Table, with the retained
birth terms for any other labels. Substitute
the indicated linear combinations of odd
sources first. An unused coordinate or
repeated source gives the usual restriction
or zero. In particular one never multiplies
averaged pair entries. In the resulting
finite sum of products of entries, telescope
the changes using (4). After summing positions
the entries for the original finite list
are bounded independently of $l$ by their
profile integrals and the fixed local
matrix bounds. The absolute error per
coefficient is at most $C v_l$ under the
common probability Haar, hence also in
variation on the named fixed graph. The
physical-order sign is applied just once
on the whole list as in Mixed entries (2).
A bounded array on that graph is allowed,
by first expanding each row in its fixed
coordinates. If taking a joint coefficient
with another observation requiring the
original noise, use the separate representation
of that noise on the same graph.

The conclusion uses fixed positive widths,
finite lists and the order
$$
           \lim_{l\to\infty}\lim_{d\to\infty}\lim_{N\to\infty}
                                                                    \tag{5}
$$
with $d$ the period and $N$ the depth on
the given selections. At each $l$ every
entry of (5) is evaluated by the same
prescription of Fixed limit. The last
refinement describes an action on limiting
tests. It is not a change to the cutoff
schedule or an identification of separately
moving fields at finite spacing. At the
identity displacement (1) gives the original
mixed entries on every fixed list. One
needs no convergence of the fine transported
columns themselves.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
