# Bounded potential query hull for the original raw moving column

The deterministic C in ACTUAL-IRREGULAR-HISTORY-INCIDENCE is fixed
before any history draw. This note identifies it for the **raw**
physical moving column of original MovingObserver/history.md §1 and
angle.md §2, not for the stationary graph, fermion propagator,
projection resolvent, or normalized output Gram. It uses the original
fixed final plateau (J,L), actual bounded predictor and repair window
theorems, and preserves every potential positive-link test and tag.

## 1. Literal one-step reads and physical stage scale

Use original Bands §1 and §4. The step from fine s to coarse s-1 has
L=L_s, J=J_s on the last constant plateau and m=J-1 centered digits.
All ordered coordinate paths for the total displacement have length
at most 2m(L-1) in fine lattice units, including every possible order.
Here the path starts at the actual embedded coarse root and ends at
the original physical fine endpoint (the observer weight itself may
repeat a path). The original spin signs and adjoint transport have no
spatial queries outside these path vertices and bonds.

For the gauge history, a raw coarse positive bond U_e uses the full
actual §7.1 patch of side (2J+6)L rounded up to odd, with the actual
shared site/bond choices. Use the patch and its original stencil
enlargements, including any adjacent root and all bounded axial
comparison alternatives, and not the finally chosen axial sample
alone. There is a finite radius b_Q(J,L) in fine lattice distance
about the embedded coarse bond anchor which contains all these
fine link and tag queries. Its existence follows from the original
fixed patch stipulated in MovingObserver/history.md and the finite
sample alternatives in Repair §3; it is not a bound on the range
of a stationary expansion. If a chosen predictor is minimizing,
its value can depend on the entire stencil, so retain the entire
stencil in this radius. The auxiliary positive bond noise is
its own physical stage label at that anchor. No previous or future
new predictor draw is inserted.

Use Repair §1: each original repair output edge has a fixed-radius
input window in its own lattice, independent of all periods. It
uses the original instruction field and Haar site-frame variables,
not a fresh repair per requested edge. Let b_rep be a finite upper
radius after adding incident vertices; take the maximum of the
finitely many adjacent repair versions required at the fixed
plateau, all their bounded record enlargements, and every original
allowed instruction. This maximum is period-independent since
the original colors and passes have fixed radii. No probabilistic
factorization is needed to bound a read list.

For the compatible fine argument of Repair §2, Integrand §1 fixes
the version using the **raw** fine V tree gauge, and coarse U_* in
the replica. The tree is taken from the original centered odd
cell, of depth at most 4L. To evaluate one compatible fine edge
the fine direct edge and the tree paths at its two endpoints are
sufficient before and after the fixed clip; all their alternatives
lie in neighboring cells of this edge. Their endpoints and roots
are at distance bounded by (for example) 12L from the edge anchor
after enlarging for neighboring-root crossings. If the replica
is not identity, its positive coarse link (or reversed link)
is incident to one of those cell roots: query the complete
coarse repair window about that actual link, of radius b_rep in
coarse units. Thus the physical fine-coordinate halo for the
compatible edge is bounded by 12L + L(b_rep+2), increasing 12L
if a fixed adjacent-block stencil is required by the original
repair comparison. All possible clips, identities, crossings and
tree gauges are retained. The smooth radial clip adds no new
spatial query. The original gauge measure still uses raw fields.

Each such query of a raw coarse link is resolved by the full
original predictor patch of the previous finer level and its
actual noise label, as above. Coarse repair queries first apply
the original local repair rule to the coarse **raw** fields,
then resolve those raw fields, never a repaired field in place
of the original conditional law. A fixed number of nested
one-step maps (path, local repair, tree clip, replica and raw
predictor) yields a finite bound W(J,L) on the following complete
one-stage dependency relation:

* an output coarse link/vertex or moving column path record
  at the given coarse anchor;
* every potentially required actual fine/coarse link, endpoint,
  positive face test, block discrepancy test, physical noise label,
  instruction/tag and positive bond anchor for its raw-column
  evaluation and regular-window geometric comparison;
* for any coarse dependency in that statement, its full
  finite stencil for resolution one stage finer.

Measure the increase of spatial radius relative to the initial
anchor in **fine** units of that stage. One may choose W as the
sum of the maximum path length, two complete predictor patch
radii, two coarse-scaled complete repair radii, the fixed
tree/clip/neighboring-stencil radius just described and a fixed
incidence enlargement. The actual source pins in §4 specify the
theorems giving those finite radii; W need not be calculated
to establish the subsequent scale bound. In particular it is
independent of the moving depth N-t, of the microscopic side,
of the actual chosen tags, and of every coefficient cancellation.

A mathematical simplification of the output coefficient does not
reduce this relation: include all raw potential reads before choices
or cancellations. Tag sharing does not enlarge the local read
*locations*: correlated values may occur across windows but those
windows retain their original finite query locations.

## 2. An exact geometric-series pullback on the original torus

Write M_s=L^(N-s) for the microscopic scale of stage s,
t+1 <= s <= N, and R=L^(N-t). The original root and every positive
link anchor embed on the same compatible physical lattice via
the centered integer cell maps; stage (s-1) displacements have
microscopic unit L M_s. A one-stage dependency bounded by W in
fine coordinates therefore has microscopic radius <= W M_s.
The same bound holds if paths wrap: it is first a signed lift
bound and then a bound in cyclic distance. Keep every same
stage physical label; do not identify different stages merely
because their anchors coincide.

Start from one specified root at t. Suppose all currently required
coarse queries (including those needed to evaluate already exposed
coarser path/repair data) have anchors within radius H_{s-1} in
microscopic distance of that root. Every finer query introduced
by the actual one-stage dependency relation has anchor within
H_{s-1} + W M_s, by the cyclic triangle inequality. Any coarser
raw link queried in the path or compatible replica is first enlarged
as part of the W relation; its finite predecessor stencil is
already included before pullback. Resolve raw coarse links
chronologically from coarse query to actual finer read, not by
requiring any later conditioning on the field. Close each
one-stage finite relation before moving one stage finer.
Inductively every potential read at every intermediate depth,
not only the terminal endpoint, lies in the radius

```
H_N <= W sum_{s=t+1}^N M_s
     = W (R-1)/(L-1).
```

This is a support/composition estimate, not a multiplication of
the number of alternatives or their weights. It applies equally
to the complete union over all choices of path order, predictor
branch, tree and repair because each local absolute radius
was taken over all of them. In a literal variable-ratio version
it suffices to know W_s <= c(L_s-1), then
W_s M_s <= c(M_(s-1)-M_s) telescopes to c(R-1). The original
MovingObserver here only needs the fixed final plateau, whose
finite W gives c=W/(L-1). No uniform variable-order repair bound
is asserted by this observation.

## 3. Complete geometric comparisons and the root support

In the actual Angle §2 regular comparison, the raw column path is
replaced by the straight finer connector for each coarse link;
the two endpoints are the literal native ones, unchanged by any
choice of transport frame. The entire fine replacement length
is bounded by a finite C'_(J,L) R by the same geometric series
of one-step path lengths and the original replacement of coarse
edges by straight segments of length L. Bounded predictor and
repair comparison walks, their adjacent plaquette triangles and
every input of those tests already have bounded radii in §1.

For a Manhattan path with signed steps the sorting into coordinate
order uses adjacent swaps and exact opposite-step cancellations.
At each stage of sorting its length never exceeds the original
total length. The vertices of every sorted intermediary walk
therefore lie within its original starting point plus that
length in graph distance. An adjacent swap tests only the
elementary plaquette of the two involved steps; its four vertices
are inside this common bound (or enlarge by two to allow anchors).
Every possible sorted walk and comparison path, including fine
direct connectors to every disjoint actual child, is thus within
C''_(J,L) R of the original root. Their seam signs are the
original signed-lift endpoint phases; they require no additional
query at a different physical point. This is a deterministic
support assertion, not the small-curvature numerical estimate
on those queries.

Choose one integer C strictly greater than
W/(L-1), C''_(J,L), the maximal child endpoint radius scaled
by R, and add four microscopic bonds and the original incidence
vertex enlargement. This C is independent of N at the last
constant plateau. The resulting single deterministic cyclic
root cube of radius CR contains every **potential** raw input,
all children, and every failed-test location used by the
original irregularity predicate. Once R/T tends to zero,
4CR+1 <= T eventually. For fixed selected period d all such
local hulls and direct paths then lift without alias at
sufficiently late stages, since n=d/a is exponentially larger.
The actual physical root grid has spacing R. It follows that
all deterministic incidence and normalized noise inequalities
of ACTUAL-IRREGULAR-HISTORY-INCIDENCE apply with this C.

The raw auxiliary column B_{t,N} is the product of the finite
path and wave maps with scalar fitted wave factors. These scalar
coefficients are parameters of the chosen common history,
not new local random-field queries. This statement does **not**
replace the full stationary graph or its exponentially long
resolvent/transport paths by bounded support, and does not
assert locality of the full uncut B B* Gram or its Moore-Penrose
inverse. Those nonlocal physical readings are taken only after
the entire raw column has been built; the original kinetic
comparison uses the raw column and then its polar identity.
The dependency hull is sufficient for that comparison, not
for arbitrary fixed-degree analytic RG-source expansion.

## 4. Source pins and scope

* Original Bands: overlap_schedule_bands_dec26.md
  blob 74bd292239c35addb62e0774ca61a0914f78a452 §§1,4.
* Original Repair: overlap_occupied_repair_dec24.md
  blob 675aca93ccc4f06c717cfcd21657901feff34368 §§1–3.
* Original Integrand: overlap_occupied_integrand_dec24.md
  blob dc0a6858fefc82611ae90ddf0666941a96b87f26 §1.
* Original MovingObserver/history.md blob
  c26dbc421d62d55680b444919292767dfb3888b2 §1.

These are the source-level bounded-window theorems of the
same original admitted history; no new fit existence, numerical
running, marked tilt, reference Gram or continuum mass gap is
inferred. The original regular-window numerical smallness
and simultaneous physical observer inequalities retain their
other donor premises. This note removes the separate
deterministic query-hull radius assumption by identifying the
original raw finite dependency relation, not the upstream
global fitted history existence. No Lean replay or U07 score
transition is claimed.

Independent deterministic replay: run `python check_raw_moving_query_hull.py`.
The exact arithmetic checks the fixed geometric telescope and
variable-ratio prefix/cyclic bounds, plus signed Manhattan
adjacent exchanges and opposite-step deletion (no endpoint or
length enlargement). It is a geometry diagnostic and not a
replay of the original local-window construction or a sample
of the physical gauge measure.
