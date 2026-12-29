# Which path derivatives can be omitted?

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

Here is a stronger form of [Separation (2)](separation.md).
The answer involves the **short** part of a graph of the
measured dependence at fixed positions. It is possible to
leave a gauge equation literal through a long common
passage, even as a factor in a product with other
growing literal rows. It need not be possible to do
so on a microscopic loop. Compare the plaquette example
of [PR 1559](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7fe55d2e1324e17905d4c6e7c1be1b0474fbeefe/n1/research/overlap_adjoint_20261205/MeasuredEquations/plaquette.md).

## 1. A network for a single assignment

Use [Columns §1](columns.md) and
[Contacts (3)–(6)](contacts.md). Work before
testing the measured variables, at fixed positions,
columns, paths and contraction choices, with the
bounds of [Separation §1](separation.md). Allow
a fixed number of additional slots already
replaced by $T_i$ as in Contacts (5), with the
corresponding link derivatives. Keep one
bounded Borel coefficient $B$ as in Columns.
Use a representation of it as a function of a
finite list of original path products.

Here and below a path product is in the
fundamental representation. Take other
representations **after** composition. A local
function using a bounded window of original links
can always be represented with those individual
bonds as edges. This includes local frames.
A gauge stencil given on long products can
use its original products. A function of all
fixed graph variables uses the common products.
For a sum over sites do this separately at each
assignment, keeping entire matrix products
between the active sites and their roots.

Split the paths into directed edges such that

* the interiors in bonds of distinct edges are
  disjoint, each edge uses its bonds once, and
  the variables in $B$ are words in the edge
  products and their inverses,
* each edge is a straight subinterval in the
  periodic lifts of
  [Passage §1](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md)
  or has a straight single-use subinterval as
  specified below, and
* there are at most polynomially many edges in $M$.
  The splitting uses positions and occurrences,
  never the value of a gauge link.

One can always use individual bonds, but that
loses the improvement. For straight runs split
at overlaps, ends and turns. Use maximal common
intervals on each line, using inverse orientations
on a reversal. Crossings can be split too.
For a nonaxial product one may retain it as
one edge if its bonds are disjoint from the
others and there is such a subinterval. Otherwise
split its ticks as above. This works for the
measured lists in Setting. It requires no sum
over color indices internal to a long cut path.
The graph is an aid to evaluating $B$. Its
individual edge products have not been attached
to the external test.

Call an edge long if it has a straight
single-use interval of length at least
$$
                         D_*=\lceil y^6\rceil                      \tag{1}
$$
as in [Source (3)](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md)
with the usual allowance for closed paths.
For example a straight segment of length $2D_*$
suffices also on a circuit. One may take a
larger threshold and declare more edges short.
The unsplit part of the chosen product is held
in the complement. Use unique undirected bonds
in this check. It is permitted to read the same
edge arbitrarily often in $B$, even beside its
inverse. Distinct edges meet at vertices, never
on bonds. Use one orientation per edge.

## 2. Haar averaging after a mixed transpose

For fixed $S$ write $d\sigma_S$ for the signed
density on original links in (6) of Contacts
after the derivatives are moved off $B$,
including the sign, normalizing factors and
all physical coefficients. For an edge $e$
let $P_e$ average the **one shared** argument
of $B$ over probability Haar. For any fixed
$P>0$, uniformly in unit graph tests, we have
$$
 \left|\int (B-P_e B)\,d\sigma_S\right|\le C_P M^{-P}
                   \qquad(e\ \text{long}).                         \tag{2}
$$
The assertion includes $S=\varnothing$ and
is valid with any subset of the *other* edges
already averaged.

To prove (2), expand the smooth differentiated
density as in Separation §1. A derivative on the
gauge measure uses a weighted face, a derivative
on the original fermion exponential inserts a
pair, and the physical kernel entries have fixed
marked order. The conditional physical factors
are independent of the selected variations
after the reduction in Columns §2. For the
absolute estimates of (2) they can either be
reinserted with their actual shared draws or
expanded in original slots. We specify the
first implementation to keep the complement
of Passage precise.

* At fixed retained output and downstream data
  use the conditional pullback of a **single**
  polynomial product. For a term with specified
  output-column indices expand those columns
  down to their original slots. One chosen
  column entry involves a sum over its
  intermediate indices. Only the first step
  uses fine links at fixed first output and
  choices. Its entry is read on the window
  of [Variation (7)–(8)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md).
  Equivalently take the downstream composite
  of columns first, then sum over the slot at
  the first output. This latter sum is
  polynomial in $M$, as are the column bounds
  there. This avoids multiplying the site
  counts at all intermediate spacings.
  The finitely many fixed windows now exposed
  include those of any auxiliary pair terms.
  With the original centered coordinates
  prescribed, the empty output coefficient in
  Passage gives their original occupied word
  on that same history, as in Distance (3) in
  Separation. The expanded column factors are
  multipliers. No independence of draws in
  coincident factors is required.
* Replace the bare derivatives by the main
  multipliers of Collar as in Separation.
  The residual is smaller than any power.
  For all the exact kernel entries and their
  derivatives in this expansion use the
  truncations of
  [Locality §2](../overlap_adjoint_20261205/marked_locality.md)
  of order $\lceil y^2\rceil$ in the operator
  series. Outside admitted links clip the
  entries to the common bounds valid on the
  support. Their errors with the retained
  measure are $C M^b e^{-c y^2}$ by the
  unmarked absolute estimate of Separation.
  This approximation is made **after** all
  the transposes. No derivative of an
  approximate multiplier is taken.
* At fixed assignment the number of specified
  slots and windows in this expansion is bounded.
  The extra windows of radius $O(y^2)$ and the
  shifted gauge sites fit the fixed exclusions
  of Source §2 with $H=\lceil y^4\rceil$.
  Apply Passage (1) with the length and
  separation of Source, using a larger power
  than the fixed absolute cost. It keeps the
  first output, choices, later data and all
  unselected bonds. All other edge products
  are in that complement because no different
  edge uses any selected bond. Every value
  needed outside the chosen interval is in
  the complement, except the occupied
  coefficient for which Passage itself gives
  the comparison. The measure with the one
  interval replaced by Haar integrates
  $B-P_e B$ to zero by translation and
  inversion invariance of Haar.

These steps prove (2). In particular no derivative
of a small *undifferentiated* variation error
was taken. The argument applies to the entire
transposed density because the new variations
are on prescribed separated gauge sites.
It is unnecessary to choose one set of bonds
valid for every placement in a sum.

Let $\bar B$ denote the result of averaging all
long edges. Apply (2) successively. Each
averaging contracts the supremum norm and leaves
the dependence on the other arguments in the
same class of bounded functions. Choose a larger
power in (2) to pay for the number of edges and
the assignment sums. This proves
$$
             \left|\int(B-\bar B)\,d\sigma_S\right|
                              \le C_P M^{-P}                        \tag{3}
$$
also after summing the absolute bounds over
assignments. There is no factor exponential
in the number of edges. The estimate does
not compare a growing graph in a derivative
norm.

## 3. The reduced short graph

Designate as protected any vertex where the
function of the edge arguments is not known
to be invariant under the vertex rotation.
Internal indices of a composed product cancel
at its intermediate vertices. Thus protecting
the ends of every original named product
suffices for an arbitrary function of these
products. If an entire contraction is invariant
one can instead use that invariance. Always
protect exposed color indices as necessary.
One may check this on each scalar assignment.
Product Haar on the long edges commutes with
the rotation on all remaining edges, since the
factors at the two ends are left and right
translations. Thus $\bar B$ is invariant at
every unprotected vertex of the short graph.

Delete the long edges. Repeatedly delete any
remaining edge with an unprotected leaf,
counting a loop twice at its base point.
Call the remaining edge set $C$. **Then
$\bar B$ only depends on the products of
$C$.** At a leaf its one incident product
is freely translated by the vertex group
while every other argument is fixed. The
function is constant in that product. The
invariance at the other vertices then
passes to the smaller graph. This proves
the assertion by induction, also for
bounded Borel functions. For an almost
everywhere invariance statement use the
vertex average to take an invariant version
first. At fixed cutoff all distinct edge
products are independent Haar under bare
product Haar by the disjoint bonds. Null
changes therefore do not affect (6).

For example if each short component is a
tree with at most one protected vertex then
$C$ is empty. A nonempty tree has at least
two leaves, so the argument continues until
no edge remains. For a component with cycles
keep the cycles and any surviving connections
between them and protected vertices. In
particular it would be wrong to discard every
bridge independently of its two sides.

## 4. Consequences for the literal rows

A motion $i$ misses $C$ if neither varied
bond is an occurrence on a surviving edge.
One may work separately on each supported
link summand of its divergence-free derivative.
If some $i\in S$ misses $C$, then
$$
                         \int\bar B\,d\sigma_S=0.                 \tag{4}
$$
In fact in Contacts (6) transpose in just
that direction first in the integral on
the right. The coefficient $\bar B$ has
no dependence on the varied links. The
other selected motions commute with that
direction. Integration by parts with a
constant in the varied variables proves (4),
including for a hard function of the remaining
ones. Equivalently approximate on those
remaining ones only.

Together (3)–(4) allow us to omit **each**
such nonempty contact separately at arbitrary
power cost. In particular one may retain in
(4) of Contacts only terms for which every
marked motion meets $C$. For this criterion
the tests at fixed assignment should be
represented on the full set of products
available to the external test. This makes
the decision independent of its values and
gives the bounds in total variation.

There is a useful version for an **unchanged**
literal. Suppose a nonempty subset of the new
gauge components misses the reduced short
graph in every assignment of their contacts.
Even one fixed such component suffices. Pair
the empty term with the contact on just this
component by (2) of Contacts, leaving **all**
other components literal. The proof of
Separation §2 gives $O(M^{-P})$ on the
pair for every $P$, with arbitrary fixed
weights on the other components. By (3)–(4)
the single contact itself is $O(M^{-P})$,
so the literal term has this same estimate.
In particular on the forest class above **no
new link contact is necessary**, even if
the equation lies in the middle of a multiply
traversed path. The unpaired-site and physical
masks of Setting are still in force.

The unreduced formula specifies a single exact
prescription independent of how the edges were
cut. The omission statement is an estimate for
its summands. If different cuts are chosen
on restricting to sublists, first use the
exact restriction of Contacts and apply the
omission estimate on each list separately.
A contact meeting the surviving short graph
is not proved small by this argument.
