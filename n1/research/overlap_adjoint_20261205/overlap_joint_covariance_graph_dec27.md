# Rigid displacements of the measured graph with its actual endpoint incidences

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

* [Polygon geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Rays and graph conventions](overlap_radial_target_dec23.md)
  **fe62ebd99083b63c2e4155ee54bd737d0ebcec7b**.
* [Measured limits §§1–3](overlap_spectrum_limits_dec25.md)
  **2f19428dc3e6a3ba6589a983ed6b1277fa321221**.
* [Sewing §§1–4, (2)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Grid halves §§1–4, (3)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Rays §4](overlap_radial_limits_dec23.md)
  **5defbed0c3ae126a9467fe703adf6bcf79ee3d81**.

## 1. Which data move

Take the **one** common measuring system of
Fixed limit §1. On a compact lift take the finite
measured graph needed in a word. Include the
positive-width grid products used by the tree
contacts, straight connectors, observed gauge
arguments, fixed-width gauge averages and any
fixed polygonal paths. A gauge-invariant test
may involve open segments as arguments. Keep
their endpoint frames. Shrinking averages and
shrinking tree profiles are treated separately
by Fixed limit §3.

An oriented system specifies the ordered axes
of the cells, their common origin, the orientations
and subdivision rules of the links and all the
limiting tie choices of Measured limits §2. These
are external data. A rigid displacement of a
system moves its **whole** geometry with these
data, supporting lines, corners, endpoint choices,
profiles, anchors and all occurrences of each
argument together. We use translations and
proper rotations, and also reflected copies
in testing adjoints. This is the joint action
tested for rays in Rays §4. The issue for a
tower is that identifying positions in the
continuum can lose a shared interval in the
actual source law.

In reference coordinates compare two kinds of
endpoints, those on a fixed grid and those in the
polygon rule. By Measured limits §2 the spatial
rounding of a polygon coordinate at a common
grid coordinate is exact. In the time coordinate
at a tie there can be two layers a fine bond
apart. Retain their actual order or equality.
The common polygon rounding is coordinatewise.
The order and identifications of any fixed
finite set of endpoint coordinates are eventually
constant along the common cutoff and period
choices. Indeed for strict inequalities only
convergence of physical positions is needed.
At equality use the chosen offsets of Fixed
limit §1 and Volume §2. On a spatial line a
difference of time layers can separate **whole
parallel lines**. On a time line it can leave
a nonempty interval with endpoints converging
to one physical point. Retain both effects.

## 2. An actual polygon realization

**Lemma.** For a fixed list all the positive-width
graph products of §1 in a displaced system can be
represented, to arbitrarily small enlargement
of their geometric supports, by actual polygon
arguments of Fixed limit on the original lattice.
Their limiting joint measure on those products
is exactly the same as the original one, including
all subdivision constraints. The assertion concerns
the Haar factor of that limit, before multiplying
by the elementary contact matrices.

*Proof.* Work first in reference coordinates.
Include the endpoints of the finitely many
grid edges and all polygon endpoints. On each
fixed grid time level $t$ used here, give its
vertices the time coordinate
$$
                         t+\epsilon\,\sigma(t),                    \tag{1}
$$
where $\sigma(t)$ is $0,1$ or $-1$ according as
the grid layer agrees with, lies above, or lies
below the polygon layer at equality. Use the
same choice at that level at all widths. The
fixed grid layers agree with one another there
since the grids are nested. The tie convention
is available at every such coordinate even if
the current polygon list misses it. Leave the
polygon vertices and the spatial coordinates
unchanged. Here $\epsilon>0$ is an auxiliary
geometric displacement for a **continuum
test**, chosen smaller than one quarter of
every positive difference of time coordinates
on the finite list. It can be as small as
required. Join consecutive grid vertices on
each edge by straight intervals. Keep the
original polygon segments. Now apply the
specified rigid displacement to this finite
set of paths.

Before applying the rigid displacement the
time order with ties on all axial lines is
exactly that of the original rounded endpoints.
The supporting spatial lines coincide exactly
when their other coordinates including the
assigned time agree. A nonaxial polygon shares
no interval with a grid edge. Neither collinearity
of polygon pieces nor the identifications of
their common vertices change. The rigid displacement
preserves precisely these interval relations.
A crossing of supporting lines does not introduce
a shared interval. If a segment is split there,
composition through that vertex preserves the
whole product.

Use Polygon geometry §1 on the resulting physical
polygon graph, without an extra measurement grid
in this argument. At a fixed positive $\epsilon$
these are ordinary fixed polygon observations on
the same selected sequence, regardless of the
angles with the lattice. The subdivision and
inverse identities hold already for the tick
paths. By Sewing (4), Fixed limit §3 and Volume
§2, their limiting variables are given by
independent probability Haar on each distinct
nonempty interval of the common subdivision,
inverting on reversal and multiplying in path
order. This law holds for fundamental SU(2)
products. An adjoint entry uses the adjoint
of that very product. The case of an axial
image is included by splitting into its
actual intervals. Different tick paths with a
private long run have independent Haar products
by the same references. Thus the law agrees
with the original measured graph. An interval
of one fine bond in the original limiting rule
has simply been represented by a positive interval
of length $\epsilon$, with its own Haar product.
Every fixed $\epsilon$ as above gives the **same**
law on the named arguments. No convergence at
an $\epsilon$ varying with cutoff is needed.
The lattice paths stay within the prescribed
enlargement by Polygon geometry §1. $\square$

## 3. Simultaneous products and restrictions

Call the law just proved the transported graph
law. Equivalently form the list of subintervals
with all their endpoint and layer identifications
in the original graph, then rigidly move this
list, retaining an interval of zero limiting
length if the actual sites are distinct. Use
the Haar rule of §2. This is a prescription
for each fixed system, with compatible marginals
on its finite graphs. It does not use a choice
of $\epsilon$ in its definition.

1. Enlarging a finite family can introduce new
   segments and split old ones. A product of
   independent Haar factors on the pieces is
   Haar. Products on disjoint old intervals
   remain independent. This also proves
   compatibility of the representations of
   a shared subword made with different
   sufficiently small positive values in (1).
   It means equality after restriction of
   the **whole** joint law. Two independent
   realizations of the same argument are never
   used in a single product.
2. Auxiliary polygon connectors can be adjoined
   in §2 on the same lift. If an endpoint is
   assigned to a particular layer, use its
   position in (1) after the rigid displacement.
   With the polygon convention it then has
   exactly the rounded site of that vertex,
   including when a path changes supporting
   line. A repeated path is the identical
   ordered product. Additional subdivisions
   needed for a larger family cost nothing by
   the first assertion.
3. Apply the same endpoint prescription at a
   negative half obtained by reflection. Actual
   site reflection reverses the normal order
   including the layers. The displaced graph
   represents these incidences by the reflected
   images of (1). Two systems separated by a
   positive gap can be realized together in
   disjoint open sets. Their Haar factors then
   factor by disjoint intervals. No disjointness
   inside either set is needed.

The transformation composes on these labels:
oriented incidence, including which layer is
used, is carried with the paths. In particular
moving back recovers all original products even
when there is a time tie. This is needed for
a fixed Borel function of several products.
Convergence in variation in the cited results
allows that function directly. There is no
continuity assumption on its values when a path
is perturbed independently.

## 4. Meaning of continuity

A simultaneous rigid motion acts on the positions
of a test distribution by pullback and on any
spin and frame labels by their indicated finite
matrices. The graph probability measure in the
identified argument coordinates is constant along
the motion. In particular no angular derivative
lands on a Borel function of those arguments.
For example for a compact position test depending
on the graph with uniformly bounded smooth
position derivatives, pullbacks vary continuously
in each uniform test norm by the mean value
theorem with one further derivative on a common
compact set. The finite volume-independent bound
Volume (4) then applies to these tests. Cell
boundaries move with the profiles, so for a test
given only within a cell the assertion uses its
fixed cell coordinates.

This claim of covariance of the joint distributions
does not give norm continuity in a probability
space of unsmeared holonomies under motion of
one graph with a second one held fixed. Indeed
for a simple polygon the real fundamental trace
has mean zero and second moment one by Haar
orthogonality. A generic arbitrarily small
translation puts a copy on intervals sharing
no subinterval with the first. The squared
$L^2$ distance of the two traces is then two.
These traces have no such norm in the positive
reflection quotient. Independent placement of
several overlapping towers is a different
experiment from moving the common system of
Fixed limit §1.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
