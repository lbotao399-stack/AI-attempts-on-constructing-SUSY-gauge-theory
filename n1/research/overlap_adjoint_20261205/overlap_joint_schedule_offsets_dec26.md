# Measured physical words at every real coordinate reflection plane

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the same November inputs as Grid halves,
in particular §125, (125.8)–(125.11).
Retain the two limits, measurements and
scalar prescription there. Here the auxiliary
samplers are internal. A measurement of the
auxiliary history itself remains subject to
the grid and margins of Grid halves.

* [Grid halves §§1–4](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Table §§1–4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Ordinary §§1–4](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Passage (7), (9)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Local (1)–(3)](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Products §§4–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection (1), (12)–(14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Limits (1), (8)–(10)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (5)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Common (1)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Forest (1)–(3)](overlap_division_forest_dec25.md)
  **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**.
* [Plane §§1–3](overlap_gram_plane_dec25.md)
  **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**.
* [Buffer §§1–3](overlap_gram_buffer_dec25.md)
  **14c4ebce9b5a33ac1f97f09c6948b71512718cbf**.

## 1. The two placements

Take the four-axis antiperiodic massless law
of Common and Fixed limit. Write $a=a_N$
for its fine mesh, $a_0$ for the terminal
mesh, $d$ for a fixed physical period,
$t=t(N)$ for the retained start and $y=x_N$.
Use every fixed list of the measured and
renormalized physical labels of Fixed limit §1,
with no observed auxiliary argument or slot.
Allow bounded Borel arrays on the specified
measured graph. For a positive word require
the supports of Grid halves §2, including the
actual measured cells, interior to the open
half. In four-space first use compact supports.
The planes at fixed period will be taken on
sufficiently large periods so that these sets
fit in the required lifts.

Fix a coordinate direction $\mu$ and real
plane coordinate $u$. Take $q_N$ nearest to
$u$ in $a(\mathbb Z+1/2)$, with one choice
on ties. Take a terminal link plane $q$
nearest $u$ in $a_0(\mathbb Z+1/2)$. Let
$v_N$ be normal to the plane with component
$q_N-q$. Then
$$
    |q_N-u|\le a/2,\qquad
    v_N\in a\mathbb Z^4,\qquad |v_N|\le(a_0+a)/2 .                 \tag{1}
$$
Indeed $a_0/a$ is odd. Shift the entire
auxiliary integration by $v_N$ for a
comparison, including every center, kernel,
stencil, placement, retained coefficient and
numerical subtraction. The two link planes
$q_N,q_N+d/2$ respect every shifted level.
This uses $d/a_0$ even. The actual bare law
and fitted numbers stay fixed. The measured
towers do **not** shift with this choice.
On the positive side use their prescribed
placements. On the negative side take the
image of every actual rounded site, path,
stencil and tie by reflection at $q_N$ as
in Grid halves §1. Take the physical label
and profile images there as well. The spin
lifts are transported with the labels. In
particular the reflected measurement is
indexed by the same abstract arguments as
the positive copy, with its own orientations.
No Borel function has to be continuous under
a displacement of links.

We compare both the original and shifted
integrations with a common product. The
comparison holds for each of the following
choices of measured data.

1. One whole prescribed measuring system,
   or its entire image under this reflection,
   with arbitrary overlaps within the word.
2. One such positive system and one negative
   image with fixed margin $\delta>0$ from
   both planes. Take a common finite family
   on each half. Decrease $\delta$ once to
   cover the changes in (1).

A whole system here uses the common origins
and subdivisions of Fixed limit. The second
case allows distinct origins on opposite
halves. It includes all cross terms in the
matrix of a finite family on that prescription.

## 2. Variation with the auxiliary arguments integrated out

For the moment fix the retained level $t>0$
and period $d$. Use a common shift $v$ of
the internal integration, either zero or
$v_N$. Denote by $\nu^{v}_{t}$ the joint
measure in the original vacuum units on
the fixed measured graphs after taking
the empty final output, with the physical
profiles $f$ and the correction of Sewing §4
in the shifted coordinates. Keep the mixed
terms of Contacts (1) with the indicated
choices. Use $H$ for fine product Haar and
$W_0$ for the measured graph map or the
ordered pair of maps. Let
$$
    m_N=\bar E\,(W_0)_*(\widehat Z E\,dH)
$$
in the notation of Sewing §1. For two graphs
use the actual two sets of placements in
the same fine links. In the notation of
Translations (5) let $\overline Z(f)$ be
the corrected **microscopic** integrated
physical polynomial with the original origin.
In source order, at each prescribed coefficient
of total degree $b$,
$$
 \boxed{\displaystyle
 \|\nu^{v}_{t}-m_N\,\overline Z(f)\|_{\rm TV}
       \le C_{b,d,t}y^{-1/60}+C_{b,d} M_{0,t-1}^{-1/20}.}           \tag{2}
$$
The constants include the bounds and positive
geometry data of Fixed limit §2 and the margin
in case 2. They are independent of the relative
positions of the two measuring grids and the
internal integration. We prove this uniformity.

**Before the graph comparison.** Translate all
coordinates by $-v$ using the microscopic
change of variables of Translations (3).
In that frame all physical operators have the
old origin and the profiles are $T_{-v} f$,
where $T_w f=f(\cdot-w)$. The correction is
$e^{D(T_{-v}f)}$ with the microscopic $D$
of Translations (5). Do not shift the rounded
measurements relative to their own systems
or recompute them from translated real points.
The profile boxes used in the estimates can
be enlarged by a fixed amount by (1).

Variation (1), (7) and Passage (6)–(9) use
arbitrary fine sites, with prescribed distances
among the sites, probes and paths. In particular
the two endpoints in Passage (8) have the
same root in that term and the length test on
the longer of the paths is unchanged. The
rotation at an unmatched root in Passage §5
acts also on the auxiliary results, whose two
occurrences in the squared norm cancel.
The same cancellation is used in Ordinary §3
on the complete-line evaluation. Local (1)–(3)
allow every fine center with the same bounds.
Thus the proof of Contacts (2) applies without
a grid alignment. With two measured regions,
the root multiplicities and path tests in
Ordinary §§3–4 can be made on their union.
At fixed margin the $10\lceil a^{-1/20}\rceil$
neighborhoods cannot connect the two regions
for large cutoff. The independent site
counting and the trace bound there apply
to arbitrary boxes. All endpoint masks and
spin transitions are carried unchanged.

Within one region the cancellations of Table
§§2–3 hold in its own coordinates, including
the reflected digit orders. Opposite regions
have no common fine endpoint. The mixed and
birth matrices consequently have zero opposite
blocks. There is no equation square after the
joint subtraction. The reflected numerical
means are obtained by the microscopic change
of variables in Grid halves §1. The same
argument applies to the gauge averages in
Sewing (3). Their variance bounds are uniform
in site translations and reflections. We
therefore have the error in Contacts (4)
and the first replacements of Sewing §2
with the claimed uniform constants.

**Which rotations are available.** In the
remaining leading term let $\sigma$ be
the marginal on the fine links of the
marked measure of Sewing §2 with its final
empty output. All auxiliary data have been
integrated. For every family of fine site
rotations $g$ and every bounded function $F$
of the original links $U$,
$$
        \int F(U^g)\,d\sigma(U)=\int F(U)\,d\sigma(U).               \tag{3}
$$
In fact make the induced transformations of
all conditional draws, including any repair
choices. The kernels are covariant, the
physical operators are color singlets and
the empty reading is invariant at every
gauge site. There is no remaining open index.
This proves (3) on each coefficient of the
complex measure. Passage (7) still applies
to it since all physical insertion operators
act on the retained data, with their norm
bounded at fixed $t,d$ by Products (12).
Consequently the step in Sewing that used
$\Lambda_{M_{s,N}}\subseteq\Lambda_h$ to
preserve observed auxiliary arguments needs
no inclusion here. This is why the present
proof cannot move a fixed observed auxiliary
history.

## 3. Local grids and one-bond intervals

Use the first power of three $h$ with
$ah\ge y^{-3}$ and the threshold
$h_*=\lceil y(\log y)^{3/2}\rceil$ of
Passage §4. For all large depths
$h>2h_*$ and $ah<3y^{-3}$. On one whole
system we can use the width-$h$ grid with
that system's own origin and orientation.
For two separated systems use the following
restrictions of their respective grids.

* All the used grid products of widths at
  least $h$ are compositions of width-$h$
  edges, including the retained straight
  connectors of Table. Keep these edges.
  For a descent crossing the scale $h$,
  the portion above it consists of such
  products and the portion below is in
  one width-$h$ cell. Complete the cells
  needed for the lower portions and for
  all smaller trees. Include the boundary
  edges of each completed cell.
* For every rounded polygon endpoint keep
  the cell on its own side assigned by the
  digit rule, with its descent $T_v$ as
  in Sewing §3 (here $v$ denotes the
  endpoint). Also keep all width-$h$ edges
  that meet a used axial grid-line interval,
  including its end pieces. One can take
  all incident cells of these vertices
  and edges. Keep the actual polygon
  products in both regions.

These additions lie within a fixed multiple
of $ah$ in maximum distance of the used
sets, since each added cell has side $ah$
and the additions require only the indicated
fixed number of layers. Thus the completed
sets, including all vertices, are disjoint
at sufficiently large cutoff. Each has at
most $4(d/(ah))^4$ distinct grid edges.
Each completed cell owns at most one extra
distinct endpoint, by the fixed positive
separations **within** that system. Face
ties use the stipulated ownership, reversed
where required.

Rotate off the union of the retained grid
vertices and extra endpoints under (3).
The computation uses only the rotations
in the selected cells. In each oriented
half-open cell every nonroot has its one
edge to the next ancestor as in Forest (1).
Even on shared faces a nonroot has a single
owner for this rule. One may include a
whole forest in every chosen cell before
forgetting the unused edges. With a fixed
additional endpoint its chain retains
just $T_v$ and the other edges average in
leaf order as in Sewing §3. The intermediate
rotations of any observed link product
telescope. Thus the averaged contact
polynomial is a function of just the two
enlarged product maps. No lower chain
on one side meets a root on the other.

Now carry out Sewing (4) on this union.
An interior run of a nonaxial representative
can be chosen off even the full grid of
its own side by the tick count there.
Its distance from the other side excludes
all products of that side. For axial
representatives off grid lines take their
straight free stretches. Use Passage (7)
there and then rotate at the endpoints off
grid lines to separate the remaining $T_v$.
On a grid line the descent is straight
from the assigned corner, including in
the reversed direction. Split every used
edge at these actual interior points.
There are at most
$$
                  8(d/(ah))^4+|S_+|+|S_-|
$$
grid intervals with $S_+,S_-$ the sets of
extra vertices. Use one set in case 1.
Separate all intervals of length at least
$h_*$, keeping common repetitions and
reversals. There is at most one interior
split per edge. Its two pieces have total
length $h>2h_*$, so at most one is short.
The interior vertex is off its own vertex
grid and belongs to no other short interval.
It is absent from the other completed
region. A rotation there therefore separates
that last product exactly, even at length
one. All these comparisons are identical
under product Haar with zero error.

The count is at most $C_d(1+y^{12})$.
Taking exponent $b+18$ in Passage (7)
and multiplying by the pointwise bound
$C_{b,d}(1+y)^b$ of Sewing §4 gives error
at most $C_{b,d,t}y^{-6}$. Undo the exact
rotation average under $H$. The integral
of the absolute coefficient of $m_N$
is bounded independently of $N$ by Forest
(2) on one system or its product on the
two disjoint systems, with the bounded
other blocks as in Sewing §4.

Consequently the first comparison on
the fixed physical list has error at most
$C_{b,d,t} y^{-1/60}$ after the earlier
replacements. The marginal of $\sigma$
with its scalar correction is the corrected
retained physical reading on $T_{-v}f$.
Apply Limits (1) at $s=0$ and Translations
(5)–(7) to that list and every sublist.
The difference from the corrected
microscopic reading on $T_{-v}f$ costs at
most $C_{b,d}M_{0,t-1}^{-1/20}$ after
multiplication by $m_N$. The corrected
microscopic reading is exactly
$\overline Z(f)$ by Translations (3)–(5)
since $v$ is a fine translation. Translating
back leaves every actual measured incidence
and every unmarked mean unchanged. This
proves (2). This last equality does not
assert microscopic translation symmetry
of a retained physical operator.

## 4. Passage to the real plane

Include (2) for both cases in the onsets
of Fixed limit §2. The only additional
bounds are those on support boxes and
positive margins of Grid halves §2.
In particular the distance between
the origins modulo $ah$ needs no lower
bound. For every fixed data set the two
experiments therefore differ by at most
twice the right side of (2), tending to
zero on that single sequence. This
includes positive words alone, whole
reflected words and reflected products
with different measured grids in the
two halves. It is a comparison of
integrals, without an identification
of conditional random fields on different
histories.

In the shifted experiment the reflection
at $q_N$ is the conjugate by translation
of the grid reflection at $q$. Thus on
the higher insertions use Reflection
(13)–(14) and the scalar congruence of
Translations (8)–(9). The support argument
in Grid halves §2 applies there without
any fixed auxiliary observation. The
higher insertions at $t(N)$ and all their
dependencies stay in the required halves.
In the measurement use (3)–(4) of Grid
halves for the equation in the insertion
and its self subtraction, with the same
$\delta$. Their estimate is uniform here
by §2, because the coordinate sums and
Variation bound are independent of the
relative origin. Include the bound in the
onset as there. With this representative
the opposite equation block vanishes,
and the separate corrections give the
joint one. All within-half contacts and
the original overlap in the action remain.
This gives strictly supported representatives
whose actual limiting pairings are those
of (2).

Under $H$ the two measured factors use
disjoint bonds. Their finite laws are
independent and the negative graph law is
the image of the corresponding positive
one. This is an equality after reflection
of **actual** sites, including all ties.
Use the unmarked change of variables
of Grid halves §1 for the remaining
numerical means. That section gives
the negative of the conjugate for each
odd pair, with the same conclusion for
the birth multiplier. The word reversal
on $2j$ such letters contributes
$(-1)^{j(2j-1)}=(-1)^j$. Odd measured
blocks vanish in the leading coefficient.
Thus each negative measured block in field
order is the conjugate of the corresponding
positive evaluation after reversal, with
the grouping signs of Grid halves §3.
The same calculation applies to the
entire image of a single word in case 1,
without disjointness. In particular the
measured limit in the image coordinates
requires no selection depending on $u$.

For the profiles of the physical labels,
$q_N\to u$ gives convergence of the reflected
profiles in every required $C^m$ norm.
Use Fixed limit §5 and Translations §3
on an enlarged compact box. Tests involving
both kinds of data are first finite sums
of products with fixed Borel arguments
under the graph identification. The
position variables can then use Volume
(4), since the supports and the bounds
of the transformed product cutoffs and
the Fourier majorant are uniform under
(1). Position profiles of the measured
data are pulled back along their actual
images. They use exactly the positive
sampling weights before the conjugation.
No assertion about varying unit-ball
sequences of graph tests is needed.

Pass first to the cutoff limits at fixed
period and then to the volume subsequence
of Volume (3). Use Volume (1)–(2) to pass
the two measured factors separately in
variation and Fixed limit §5 for square
sums by truncation. For each finite
linear combination take the union of
the finitely many compact supports.
Write $\omega_\infty^{\rm phys}$ for the
corrected physical singlet functional
with no other insertions, and use
$\mathcal M_+$ of Grid halves §3 at the
volume limit. With $\Theta_u$ the physical
reflection in the chosen coordinate
plane, the result on this joint list is
$$
 \begin{aligned}
 \omega_\infty(\Theta_u F)&=\overline{\omega_\infty(F)},\\
 \omega_\infty((\Theta_u P)Q)
      &=\omega_\infty^{\rm phys}
             ((\Theta_u\mathcal M_+P)\mathcal M_+Q),\\
 \sum_{\substack{i,j\\\mathrm{positive\ words}}}
      \overline{c_i}c_j\,\omega_\infty((\Theta_u P_i)P_j)&\ge0 .
 \end{aligned}                                                       \tag{4}
$$
In the first line use case 1 and the
adjoint of Translations (10). In the
second use case 2. The remaining words
are gauge singlets, supported in the
open half, with parity unchanged on
every surviving measured term. Apply
Translations (10) to these words for
the third line. Both parities and the
null-space description of Grid halves
§4 apply. No extra pointwise margin is
needed beyond compact support of the
positive data inside the half space.

On a common aligned plane this gives
exactly the restriction of Grid halves
(6)–(7). The construction concerns every
real offset on the four coordinate axes.
It does not compare general overlapping
translated measuring towers, move an
observed auxiliary grid, or prove symmetry
under oblique reflections.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
