# One marked occurrence among monotone transports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6abc79158a784995d0b6afee2e4951145145b5cd).

## 1. Setting and conclusion

Work throughout with the original hypotheses and order of
[Frames §§1–4](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md) and
[Local tangents §§1–2](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md).
In particular use the massless $SU(2)$ adjoint Majorana
half-overlap with the fitted smooth collar and Wilson weight,
periodic gauge and antiperiodic spin in all four directions,
trivial imposed center, zero angle, the fixed orientation and
positive exponent. Use one signed vacuum division, including
all kernel saturations, the increasing schedule and its
coupling and zero-energy selections. Keep the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 118–120, especially Proposition 118.6 and Lemma 118.7,
pp. 954–955, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.
First take the microscopic limit at fixed selected physical
period $d$. Use the same later local period limit.
All estimates are conditional on the cited analytic inputs.

Take fixed sufficiently late retained level $t$, $a=a_N$,
$y=x_N$, $n=d/a$. Write $P_y$ for a polynomial in $1+y$
at fixed data and degree, which can change at each use.
The tested argument is the entire coefficient vector and
history at and below $t$ and the measured graph $W$
of Frames, including its nonaxial polygons and growing grid.
A bounded Borel test can use these arguments jointly.
The marked occurrence belongs to an elementary path factor.
The test itself is held fixed under differentiation.

Use the auxiliary path setting of
[Transport §§1–4](../overlap_adjoint_20261205/overlap_breaking_rays_graph_dec28.md).
In addition to the measured products and $P_y$ specified
straight intervals, allow a fixed number $k$ of adjoint
coordinate-monotone paths in the common lifts. Resolve
boundedly many lifted pieces first. Each can have many turns.
All positions are fixed in this lemma. Choose **one use**
of one path. Insert the tangent of one link in the product
at a specified traversal, including the inverse sign on a
reversal. Use either actual endpoint of the velocity as in
[Shift §2](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md).
Factor out the numerical coefficient for now. At the
selected bond the remaining color data can involve the link
itself, a generator and the original fine velocity coordinate
with all its possible prescribed incidences. Other uses of
the path or link remain undifferentiated.

**Claim.** There is a set of at most $P_y$ possible bonds
of the marked occurrence, chosen from path and graph positions
alone, outside which the signed contribution costs $O_A(a^A)$
for every fixed $A>0$, even after summing over the omitted
bonds. It is enough that the rest of the integrand at fixed
sites obey the complementary argument and window conditions
of [Layers §§1–2](../overlap_adjoint_20261205/overlap_breaking_rays_layers_dec28.md)
and [Source §2](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md).
Section 5 specifies this for the application. A coefficient
of size polynomial in $1/a$ at one bond is harmless in
this assertion. The lemma counts possible positions of
one insertion. It gives no bound for the variation of a
test of every link on a ray.

## 2. Two projections around a marked occurrence

In an interval of coordinate layers orient each path as in
Layers §1. Reversals are restored by transpose on the
orthogonal matrices, also on their derivatives. The sign
of a differentiated inverse is retained. Each nonempty
bond pattern is the string of signed occurrences in
$\{-1,0,1\}^k$. Use the class projector $P$ of
[Rotation §1](../overlap_adjoint_20261205/overlap_breaking_rays_rotation_dec28.md).
It is the independent Haar integral per nonempty class
of **equal signed rows**, with one simultaneous rotation
on the members of each class. Empty rows are identities.
Every layer subinterval product $T$ satisfies
$$
                         TP=PT=P.                                 \tag{1}
$$

Write $J_i(v)$ for the infinitesimal adjoint on the chosen
member $i$ in the direction of a real color vector $v$,
with identity on the other slots. On an interval containing
the mark its class is nonempty. If $U$ acts simultaneously
on the members of this class by an adjoint rotation $R$,
then $PU=P$, $U^{-1}P=P$ and
$U J_i(v) U^{-1}=J_i(Rv)$. Hence
$P J_i(Rv)P=P J_i(v)P$. Take the identity and the three
half turns about the coordinate axes, all realized in
the adjoint of $SU(2)$. Their color images of $v$ add to
zero. By linearity
$$
                          P J_i(v) P=0.                           \tag{2}
$$
See [Generator.lean](Generator.lean). This is a calculation
on a **single member**. The sum of derivatives over the
class is unnecessary.

Suppose left and right of the marked layer there are each
$L=\lceil y^9\rceil$ successive disjoint complete blocks of
layers, each containing every pattern of the whole interval.
Use Layers (1) separately on the two flanks. Their projectors
coincide with the projector of the whole interval, since
row equality and nonemptiness depend only on which patterns
occur. In the central part retain the actual link matrices
and velocity. A cut through one bond on the tensor can
be placed before or after its simultaneous uses in that
layer. More precisely, split at that bond on its entire
equal-row class. These paths have the same ordered word.
Each other class can place its cut at a word boundary.
Both side products act identically within each class, so
both satisfy (1), including for a split inside a layer.
On the marked factor the insertion is $J_i(v)$, possibly
with a sign and a transported $v$. Equation (2) applies
for every such value. Thus the double replacement is zero.

For the first replacement keep the other flank and central
part in the complement. For the second keep the first
fixed projector and the central part. All selected links
are disjoint from the protected data, with the original
excluded windows as in Layers. The cost of the two errors
is $O_A(a^A)$ by that lemma. No independence assertion
about adjacent portions of the original gauge law is used.

## 3. Only polynomially many exceptional layers

In a given gap, give each ordered layer its set of occurring
patterns. An active layer is **exposed** if there is no
interval made of $2L+1$ consecutive nonempty blocks with
the same nonempty set of occurring patterns in every block
and this layer in the middle block. A block may contain
empty layers. Every unexposed active layer admits §2.

If the alphabet has size at most $r$, strictly fewer than
$(2L+1)^r$ layers are exposed. Indeed the empty alphabet
has no active layer. Given $(2L+1)^r$ exposed layers,
divide them in order into $2L+1$ groups with
$(2L+1)^{r-1}$ members each, and use consecutive intervals
separated just before the next group. Each interval must
contain all $r$ patterns. Otherwise apply the induction
hypothesis inside that interval. Exposure in the original
gap implies exposure on each subinterval containing the
candidate. The middle group now contradicts exposure.
This proof allows the interval where §2 is used to depend
on the position of the mark. See [Layers.lean](Layers.lean)
and [Cuts.lean](Cuts.lean) for the bound with padded empty
layers and the cardinality argument. Here $r\le3^k-1$.

This universal bound is sharp for abstract layer systems.
Start with the empty word $w_0$. On $r$ symbols use the word
$w_r=(w_{r-1}\,r)^{2L}w_{r-1}$ with singleton layers.
It has length $(2L+1)^r-1$. An interval as in the definition
of nonexposure cannot use symbol $r$, since each of the
$2L+1$ blocks would have to contain one of just $2L$
occurrences. So it would lie within one copy of $w_{r-1}$,
which is impossible by induction. Thus every layer is
exposed. This sharpness concerns words alone. Path geometry
may allow fewer layers.

An exposed half-integer layer has at most one axial bond
per path. In an exposed integer layer use one fewer coordinate
and repeat with the subpaths there. A path visits this
slice consecutively. Reorient the subpaths if needed.
In the last coordinate an integer layer has no bonds.
There are at most four stages. The number of possible
positions is polynomial in $1+y$ for fixed $k$.

## 4. Keeping the actual measured graph

First make the finite projection in the nonaxial measured
variables of Transport §2. On the interior parameter run
of a nonaxial representative, split also at the marked
bond and avoid it. Intersections of each monotone path
with that run are single intervals per lift. Thus some
subinterval of comparable length remains available.
Every use is through that subinterval or its inverse.
The added tangent still has bounded adjoint degree in its
product, since its cut and velocity link are outside it.
Use a fixed degree cap counting both pieces of a cut path.
The same finite projection works for all choices of bond.
Only its proving subinterval can depend on the bond. The projection of
the Borel test and its expansion in adjoint entries give
the same bounded cost as in Transport. The extra measured
paths are a fixed number of monotone factors with their
straight connectors. Inverses and repeated uses are restored
on the original common products.

Protect all $P_y$ straight reads as in Transport §3. In the
first coordinate, isolate the integer layers of transverse
reads and the ends of axial reads and of every intersection
with those reads. In a gap a path using a protected axial
bond has just that whole through portion. Record it as
one straight interval with its uses. The other through
portions are bond disjoint from these protected readings,
so §§2–3 apply to their tensor. In a marked or exposed
integer layer recurse with its protected transverse reads.
Only polynomially many new layers or intervals are needed,
as in Transport §3. The estimates in §2 are used for the
one selected cut, with the other subproblems in the
complement.

A cut on a protected straight portion needs an additional
argument. Split the collinear readings at their original
ends and at all intersections of the monotone paths with
that line. There are at most $P_y$ such ends. In the interior
of any resulting stretch, if at least $D_*=\lceil y^6\rceil$
bonds are available on both sides, use
[Marked transport §2](../overlap_adjoint_20261205/overlap_marked_transport_dec29.md).
The two independent replacement stretches give a Haar prefix
at fixed total product and fixed velocity link. Every other
occurrence uses the same total product or its inverse.
The tangent contains the conjugated generator of mean zero,
also for the inverse and the transported endpoint. This leaves
only $P_y$ boundary bonds. All split ends were chosen before
the complementary local summations.

## 5. Permitted exclusions

Use the microscopic coordinate and derivative estimates of
[Passage](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md)
in the exact form used by Layers §2 and Transport §4.
An assigned output multiplication has its first window and
all permitted later data, as in
[Variation (7)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md).
Keep the velocity link itself and its possible fine contact.
One may skip boundedly many additional fixed-site windows,
including clover leaves. They can lie next to the cut.
The estimates in Layers use strictly fewer than $L$ complete
subintervals to choose their separated probes. On straight
portions Source §2 needs only $O_A(y^5)$ bonds in the
$D_*$ stretch. These choices can depend on expanded local
positions, although the surviving layers and bonds above
do not.

For the one derivative of a local column use the invariant
truncation of
[Local singleton §4](../overlap_adjoint_20261205/overlap_local_singleton_dec29.md)
in the errors, choosing the fixed power large enough first.
All site choices, bonds, widths, coefficients, scalar
subtractions and fixed-order exterior costs in these errors
are at most polynomial in $1/a$. Therefore choose the error
power after fixing those bounds. Only on this error side
need the free local sums be expanded. On the surviving
positions a cut path is just two additional monotone pieces,
a bounded generator and link, and the prescribed velocity
data. The summed local estimate of Local singleton §2
explicitly allows these monotone readings.
