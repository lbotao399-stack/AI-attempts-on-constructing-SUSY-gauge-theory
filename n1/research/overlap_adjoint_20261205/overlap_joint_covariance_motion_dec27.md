# Euclidean action on the measured factor of the common limit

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

* [Measured columns §§1–4, (1)–(3)](overlap_joint_covariance_local_dec27.md)
  **f313563a52e2686f529c1ac126859c21336d48d8**.
* [Graph §§1–4, (1)](overlap_joint_covariance_graph_dec27.md)
  **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**.
* [Cells §§1–4, (1)–(5)](overlap_joint_covariance_cells_dec27.md)
  **c97997802f0e42f8f3f861d6c1ad1acb042ef834**.
* [Births §§1–4, (1)–(4)](overlap_joint_covariance_births_dec27.md)
  **0b341b33655da0de457fce1398ceb32b869fe49e**.
* [Table §§1–4, (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Gauge averages §1, (1)](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Measured limits §§1–3](overlap_spectrum_limits_dec25.md)
  **2f19428dc3e6a3ba6589a983ed6b1277fa321221**.
* [Rays §4](overlap_radial_limits_dec23.md)
  **5defbed0c3ae126a9467fe703adf6bcf79ee3d81**.
* [Grid halves §§1–4, (3)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Spin basis §§1–3](measure_and_chiral.md)
  **1fd51842e3580d4434ec28a75565c891257b1d13**.
* [Mixed entries §§1–4, (1)–(6)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.

## 1. The transformation

Take all physical measurements of Fixed limit §1
on a compact lift, without the polynomial marks
for now. Thus the coordinates at positive widths
use a **common** measuring system. A reflected
copy across a strict gap is also permitted.
In particular the measured coefficient measure
$\mathfrak m_{I,\infty}$ of Volume §§2–3 on
the named graph $W_0$ uses one ordered list
$I$, with its actual repetitions, corrected
equations, common births and gauge averages.
Use the physical positions of all the profiles.
We compare the measures with group elements
at corresponding graph arguments identified,
inverting for reversed traversals. Color indices
at corresponding endpoints use corresponding
gauge frames.

Take a translation and an element of
$\operatorname{Spin}(4)$, acting by the
corresponding proper rigid motion on space.
Write $S$ for the spin matrix acting on
the column of gluino fields in Rays §4.
For a spin test $f$ paired by transpose
with the column, and $x'$ the image of $x$,
use
$$
             f'(x')=S^{-T}f(x),\qquad
             S^{-1} C^{-1} S^{-T}=C^{-1},                          \tag{1}
$$
where $C$ is the charge matrix. The second
identity follows by exponentiating the
charge relation for the Clifford generators.
Use (1) on both ordinary and equation tags.
Keep their original field units. On the
other labels use these rules.

1. Move cells, axes, paths, subdivisions,
   anchors, endpoint layers, profile domains
   and stencil locations as in Graph §1.
   Pull back scalar profiles and Borel functions
   of the named products. Carry the same corner,
   orientation, type of descent and path rule
   on each cell. Positive gauge widths and
   their fourth powers are unchanged.
2. On the sixteen local column coefficients
   use Measured columns (2) in addition to
   (1). This fixes the four residual species
   after orthogonal projection off the plane
   directions. In particular use (3) there
   on the scaled spatial face. On a ray,
   retain the color test at the moved anchor.
3. On point profiles from shrinking tree and
   gauge rows retain the actual width sequence,
   stencil prescription and sampling type.
   Rotate the spin tests as in (1). A shrinking
   gauge average measures a scalar with a
   fixed stencil label. It has no free tensor
   index from a fixed macroscopic plane.

**Proposition.** With these rules the measured
coefficient on the transported system equals
$\mathfrak m_{I,\infty}$ in the indicated graph
coordinates, as a finite measure. Each transported
coefficient is a limit of tests on the same
selected sequence. There is one compatible
continuous action on the limiting position
distributions, respecting sublists and adjoints.

## 2. Equality in the fixed lists

Use the actual tests of Cells and Births for
the transported positive-width rows. Take the
cutoff and period limits first at each fixed
representation, then the refinement of Cells (5).
Ordinary noiseless labels need only Cells.
Gauge measurements at positive widths are
finite Borel functions on the same displaced
graph of Graph §2. In particular every fixed
positive gauge average of Gauge averages (1)
uses its original sum with weight $u^4$ at
width $u$ and the corresponding values of
the profiles. In a fixed compact set it can
be expanded in individual stencil readings
on that graph. Use the original physical rays
at the moved anchors, the original sixteen
rows with the indicated coefficients, and
the actual shrinking labels with the pulled
back profiles.

We check the full coefficient before testing
on $W_0$.

* For each fixed-width mixed entry use Cells
  (1). Its matrix $Q_{ij}$ from ordinary corner
  to equation corner uses the corresponding
  products of the transported graph. It is
  zero on the same pairs, including the
  two different straight types. It commutes
  with the spin operations. The intersection
  is moved rigidly and its volume measure is
  unchanged. Thus the change of variables
  and (1) preserve the entry. The same holds
  for Births (4), with multiplier
  $\min(u_i,u_j)/2$ on two noisy widths
  $u_i,u_j$. Neither step takes a separate
  Haar expectation of a connector.
* On rays the equality of anchors is
  preserved in both directions. The identity
  pairing on coincident anchors is unchanged
  by (1). The extra ray anchors in Cells §2
  avoid every fixed anchor eventually. For
  the local entries use the full Gram identity
  in Measured columns §§3–4. It applies even
  when both local types and the spatial
  readings occur in one coefficient.
* For two shrinking tree widths $u\le v$
  let $\lambda$ be the selected limit of
  $u/v$ in Fixed limit §3. The ordered
  mixed entry becomes
  $$
    \lambda^4\int f_i'(x')^T C^{-1} f_j'(x')\,d^4x'
        =\lambda^4\int f_i(x)^T C^{-1} f_j(x)\,d^4x .                \tag{2}
  $$
  This includes the unblocked width.
  The entry against a fixed positive tree
  width is zero. The same reference gives
  zero for any birth involving a shrinking
  width. These conclusions hold also with
  the extra **fixed** widths of Births at
  each refinement.
* For a shrinking gauge average take its
  selected original stencil expectation
  times the integral of the profile as in
  Fixed limit §3 and Volume §2. This
  expectation is the same since the actual
  stencil label and width sequence in the
  representing experiment are unchanged.
  The change of variables has Jacobian one.
  At a fixed microscopic width one can also
  use its identity value. We do not assign
  that value to all intermediate widths.

These are all surviving entries by Table
and Fixed limit §3. In particular there is
no residual equation square and no extra
ordinary contribution. The diagonal in the
position variables, its measure and all
spin pairings are preserved. Mixed entries
with the other families are zero also in
the representation by Cells §3 and Births §4.
The stated operations on spin and label tests
are linear, so the same substitutions apply
to both ends of every polarized correction.

Extract after forming the ordered exponential,
with the half on the skew ordinary form and
the sign of Fixed limit §4 for passage to
field order. For a fixed finite list this
is a finite sum of products. Births §4
cancels its frame factors in each entry.
By Cells §4 the integrated errors at
refinement $l$ in the resulting limiting
coefficient are bounded in variation by
$C v_l$, where $v_l=3^{-l}/32$. In this
use the original profiles and every positive
width are fixed. After cancellation and
projection no growing list of graph entries
remains. Graph §§2–3 supplies precisely
the original joint probability on the
surviving arguments, including every
additional layer at a tie. This proves
the proposition on finite lists in variation.
In particular one can test by the same
bounded Borel function of several of those
arguments, even one reading all connectors.

## 3. Row completions and continuity

At fixed original widths a bounded graph row
expands in the finitely many deterministic
coordinates of Fixed limit §5. Apply §2
linearly, with the **same** graph arguments
for the entire array. Its bound follows
by the absolute coordinate costs there.
For completed deterministic rows, let a
truncated row keep finitely many widths.
The two squared budgets use $u^4$ and
$u^5$ times the squared counting norms
in the actual cells. The permutation
of cells to their images and the unitary
spin action preserve these costs. Within-cell
data have the same supremum costs in their
transported charts. For the absolute costs
of Borel spin coordinates a fixed matrix
norm bound suffices.

By Volume (1), truncating a single row in
the **original** coefficient costs in variation
at most a fixed constant times its tail norm
at fixed degree and unit other budgets.
By §2 exactly the same inequality holds
between the limits of two transported
truncations, including when they are tested
on a smaller fixed graph by restriction.
Telescope in the rows. Hence both sides
have the same unique extension to those
completions. The representing order is
the selected cutoff and period limits,
then the refinement for the finite lists,
then the row completion. In particular
we have not summed the separate first
budgets for all the differences in Births
(3) uniformly in the refinement.

For smooth joint position tests use Volume
(4) in the same order, expanding only the
positions, with Borel graph coefficients.
For clarity, on $q$ continuous positions
the product of the $q$ separate mode costs
is bounded by $C(1+|n|)^{mq}$ at frequency
$n\in\mathbb Z^{4q}$, where $m$ is the
separate order of Volume §3. For pure
measurements one can use its value at
zero polynomial labels. The uniform
$C^{(m+4)q+2}$ norm gives summable majorant
$C(1+|n|)^{-4q-2}$. At each fixed refinement
the substitution of Cells §4 for a profile
uses a smooth cutoff and convolution on
the corresponding cell. It is bounded
on the separate profile spaces there,
with constants allowed to depend on the
refinement. After the two physical limits
the estimate independent of the refinement
for a **fixed finite original list** follows
directly from §§1–2. Indeed the mollified
suprema are bounded by the original
suprema, each color matrix is bounded,
and integration over all the small cells
costs at most the volume of the original
support box. The noise factor after the
frame cancellations is bounded by the
original width bound times that volume
and the profile costs. Thus the majorant
applies at this last stage too. Alternatively
take the finite product sums through §2
first, then use Volume (1) and (4) on
their limits. The two interpretations
agree on every such test.

The rigid motions act continuously with
the graph arguments and cell coordinates
identified. For smooth test positions
use the chain rule and one more derivative
on a common compact box as in Graph §4.
For continuous compact scalar profiles use
uniform continuity, and for Lipschitz
profiles in point integrals use the
supremum estimate just proved. On the
row spaces use the finite truncations and
their locally uniform tail bounds. The
identified coefficient measure on the graph
is constant by §2. This proves continuity
of the limiting distributions under the
joint action. It does not imply continuity
in the gauge probability norm under motion
of just one unsmeared polygon.

## 4. Composition and reflection

The action is on the limiting tests with
the external measuring system carried
along. A second motion takes the displaced
axes, endpoint layers and other labels of
the first to those of the composite.
Use Graph §3, (1) and Measured columns
(2). In particular the lifted central
element over the identity acts by a
minus on every gluino and leaves all
geometric labels unchanged. These rules
commute with restriction. The products
of §2 involve no arbitrary choices from
a representing refinement in their values.
Composition acts on the **named** labels,
not by subsequently rotating an individual
finite approximant with extra rays still
present.

For a coordinate reflection normal to
axis $\mu$ use the actual image convention
of Grid halves (1)–(2), with antilinear
spin test $f\mapsto C\gamma_\mu\bar f$
and the indicated reflection of positions.
Here $\gamma_\mu$ is the Hermitian Clifford
matrix. In this basis
$\overline{\gamma_\nu}=-C\gamma_\nu C^{-1}$
and $C^2=-1$. For proper spin rotations
$\overline S=C S C^{-1}$, by even Clifford
products with real coefficients. Consequently
$$
 \begin{aligned}
 (C\gamma_\mu)\overline{S^{-T}}(C\gamma_\mu)^{-1}
    &=\gamma_\mu^T S^{-T}\gamma_\mu^T\\
    &=(\gamma_\mu S\gamma_\mu)^{-T}.                               \tag{3}
 \end{aligned}
$$
The last spin element covers the vector
rotation conjugated by the reflection,
since the two vector minus signs from
Clifford conjugation cancel. This proves
intertwining on spin tests, including
the corrected equations.

For the local species first use the actual
reflected leaves, with the reflected
clover planes. The Gram entries in the
image basis are identical by Grid halves
§1. In a fixed basis for the planes their
action includes the axis signs. In either
description the orthogonal projection
onto the planes is carried to the
corresponding projection since the
pairing is preserved. The four residual
species are carried to their respective
images. Measured columns (2) therefore
intertwines the conjugated plane rotations
also on the raw spatial labels. This does
not replace an upper face by a lower face
at a microscopic site. For all other
external data reflection transports the
incidences, paths, stencils and spin
transitions as in Grid halves §1 and
Graph §3. Thus after moving a whole
reflected experiment by a proper motion
one has the corresponding reflection at
the moved plane with (3).

Each odd pair contributes the negative
conjugate on reflection by Grid halves
(2), also for the common births. On
$2j$ measured odd factors order reversal
contributes $(-1)^j$, cancelling these
signs. An odd measured coefficient
vanishes. The result is conjugation on
the reversed block. This agrees with the
actual single image and separated halves
of Offsets (4) for every real coordinate
offset. For a rotated pair the representing
measurements can be kept inside the two
open halves by Graph §3, Cells §4 and
Births §4. Their limiting cross entries
vanish by disjoint positions and disjoint
Haar intervals. This gives the same rule
on transported pairs. No independently
positioned overlapping tower or rotation
of an observation of the auxiliary
integration history is used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
