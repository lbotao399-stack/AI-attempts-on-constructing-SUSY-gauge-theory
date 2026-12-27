# Scientific review of the graph law under a common displacement

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Graph §§1–4](overlap_joint_covariance_graph_dec27.md)**
at **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**
for the graph probability law before the elementary
contact matrices. I matched all nine proof references
to disk and main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955.
The transfer takes the whole ordered insertion with
its common draws. Separated factorization there alone
does not give the Haar law. I use the cited adjoint
comparisons under their analytic hypotheses, with one
massless adjoint Majorana overlap, periodic SU(2) links,
four antiperiodic spin axes, zero angle, trivial imposed
center, every saturated term and the original vacuum
denominator. The older ray paper supplies path conventions
only. Its positive mass and spin seam are not used.

## 1. Actual incidences

[Measured limits §2](overlap_spectrum_limits_dec25.md)
**2f19428dc3e6a3ba6589a983ed6b1277fa321221**
uses common coordinate rounding on polygons and nested
integer grids. At a spatial grid value the rounding is
exact. At a tied time the two neighboring fine layers
must be compared at the sites. The countable choices in
[Fixed limit §§1,3](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
and [Volume §2](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
fix the order at every grid time, even before a polygon
using that coordinate is added.

In Graph (1), $\epsilon$ is the displacement length and
$\sigma(t)$ the signed grid offset from the polygon layer
at time $t$. For two different time values the separation
decreases by at most $2\epsilon$, less than half the original
distance. At equality the signed difference becomes
$\epsilon\sigma(t)$. The grid vertices at all widths share
the same offset. Hence each spatial edge stays straight,
and its time layer agrees with a polygon's precisely when
the original rounded layers agree. For temporal edges the
same order gives every collinear cut, including an interval
of one fine bond even when both physical times tend to the
same value. Ignoring the sign or replacing both layers by
the common limiting time would fail these tests.

## 2. Realization and restriction

After this placement a rigid motion preserves the interval
incidences. Use [Polygon geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
**6dc049b49cee78b5b1e9a71b4d10fd00046204ea**
on the entire finite graph. At an inserted point on a line
the inverse end connector and the new start connector
cancel. Consecutive tick products compose even for a
backtrack. Distinct supporting lines can meet at a common
rounded site without sharing a connector. On an axial
line the tick word reduces to the straight product.
These identities concern actual lattice paths.

At fixed $\epsilon$ each distinct positive subinterval
has an interior piece away from the other representatives
and endpoints. The paths stay within a constant times
the tick spacing of their segments. For a nonaxial piece
the unused long run of [Sewing §3, (4)](overlap_joint_schedule_sewing_dec26.md)
**599d8226d8e7f5990d673531c3631825515b9c8b**
separates its product. Axial pieces use the actual splits
and the endpoint rotation after removal of long pieces.
Thus one can use only the polygon observations, projecting
out unused grids. Fix $\epsilon$ before taking cutoff at
fixed period, then the selected period limit. The support
enlargement can be made arbitrarily small in this order.
No uniform onset as $\epsilon$ tends to zero is required.

Refinement multiplies independent probability Haar variables
in path order on each old interval. The factors of different
old intervals are disjoint. This gives the same joint law,
including all repetitions, inversions and adjoints of the
same fundamental products. The equality for two choices of
$\epsilon$ concerns their projected laws. When adjoining a
connector use its allocated endpoint layer in the common
realization. Independent drawings at different displacements
would lose even the diagonal law of a repeated argument.

## 3. Reflected halves and scope

[Grid halves §§1,3](overlap_joint_schedule_halves_dec26.md)
**9488b30ffc1686bfc4ad72498be5cf0289237307**
and [Offsets §§1,3–4](overlap_joint_schedule_offsets_dec26.md)
**bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**
reflect the actual sites and paths. The normal order reverses
and a lower corner becomes an upper corner in that direction.
Rounding a reflected coordinate anew need not give that site.
Reflection transports the incidences, and negative-half
evaluation of a conjugated graph test gives the conjugate
integral. With a positive gap, first choose both enlargements
inside their respective halves. The Haar variables factor
between the halves. Arbitrary overlaps inside a half still
use the one joint law.

In those identified coordinates total variation permits a
fixed bounded Borel graph test. The position pullbacks use
the next uniform derivative on a common compact set in
Volume (4). Cell tests use moving cell coordinates. This
gives no continuity for moving one unsmeared graph while
holding another fixed. For two generic translates of a
simple loop the fundamental traces have second moments
one and mixed moment zero, so their squared probability
distance is two. The graph calculation makes no claim on
independently overlapping towers, elementary contact rows,
shrinking laws, unrestricted physical covariance or the
full positive reflection space. No grade.

## 4. Finite checks

I used **git rev-parse**, **git hash-object**, **rg**,
**sed** and **python3.13 -I -B -W error**. The
[joint checker](check_overlap_joint_schedule_dec26.py)
**5227b80569c55122c7cd6165b709f4c02eb71cb0**
passed 13 tests and the [radial checker](check_overlap_radial_dec23.py)
**633a1fbf95e806e68c2292cd7a08edb82b5cc09f**
passed 23,459 checks.

My independent integer model included all 243 assignments
of the three offsets on five times, including mixed signs
as a stress test. Three rational displacements, including
a proper rotation and a reflected image, preserved 459,270
ordered collinearity records and 317,115 vertex comparisons.
I checked 810 nonzero offsets for both the short interval
and the distinct parallel lines. On meshes with inverse
spacing $32\cdot3^j$ for $j=2,4,6$ I used the actual tick
rule on seven directions, including tied dominant axes.
I checked 21,504 subdivisions including backtracks, 2,688
reversals, 768 axial reductions and 10,752 reflected paths.
In 54 time ties reflecting the actual site differed from
rerounding with the original tie convention.

On the eight unit quaternions of the quaternion group
I compared 32,768 refined products to 512 coarse triples,
including repeated products, reversals and the adjoint.
Each triple had 64 lifts. Swapping the first two factors
changed their product in 12,288 cases. These finite checks
test incidence and order only. The analytic comparisons
remain essential.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026 UTC.
