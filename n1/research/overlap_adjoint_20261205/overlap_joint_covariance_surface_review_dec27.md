# Scientific review of compact exact center changes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed
Motion and Evaluation.

**ACCEPT [Surface §§1–3, (1)–(6)](overlap_joint_covariance_surface_dec27.md)**
at **f75dc82d506de5a2e8860f9adef30cbbca1de9fe**
for compact exact backgrounds and the indicated
observations. The thirteen inputs match disk and
**bb92385630d6e0f3420ed5e2dae6547efa42799f**.
The ten preceding this branch match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked pp. 954–955 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 and Lemma 118.7 retain the
ordered product with shared variables and its
support conditions. Assume the schedule estimates
of §§7–16 and 118–120 and the cited adjoint inputs.

## 1. Background and normalization

[Spin declaration §§2, 4–5](../../milestones/overlap_spin_1_12.md)
**9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**,
[Original trajectory §§1–4](overlap_antiperiodic_common_dec25.md)
**7b906167516995dad0b39bbe0d74309ae5ea4eb4**,
[Alignment §§1–2](overlap_schedule_common_dec26.md)
**c07cdcd69795530093b3566ba10ce8640ca61923**
and [Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
give the massless adjoint Majorana overlap, spin
antiperiodic in all four directions, periodic SU(2)
links, zero angle and trivial imposed center on
the fitted trajectory. Alignment (1) keeps the
microscopic spacing and bare coupling. The compact
background is an external response.

Use the corrected plaquette weight of
[Center collar](nonabelian_center_index.md)
**2d17682fdcb527df320e3797973cdd1b4a13802c**
and the bond cochain $\lambda$ of
[Compact center surfaces](four_space_center_surfaces.md)
**9074d76da1b1626eeeea8346bf2be0b8ad9de9d7**.
For $B=d\lambda$ and $U'_e=(-1)^{\lambda_e}U_e$,
reversing an edge inverts its link and leaves its
central sign unchanged. Thus
$$
      U'_p=(-1)^{B_p}U_p,\qquad
      (-1)^{B_p}U'_p=U_p,\qquad
      \operatorname{Ad}U'_e=\operatorname{Ad}U_e .
$$
The smooth collar, Wilson weight and Haar volume
are identical after substitution. Each fixed
spin seam multiplies exactly the same adjoint
hopping term. Hence the Wilson sign, overlap,
kernel projections and oriented exterior source
polynomial agree even at a vanishing vacuum
Pfaffian. All saturations and the one original
vacuum denominator are preserved. Every neutral
kernel, field-strength reading and subtraction
uses the lifted links, restoring the original
conditional experiment with all shared choices.

For two compact fillings of the same boundary
the difference bounds a four-chain in a containing
box. Its dual site signs relate the lifts.
Neutral invariant tests and closed raw signs are
independent of this choice. An open comparison
retains the specified lift and endpoint frames.

## 2. Open paths on the filling

[Polygon geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
**6dc049b49cee78b5b1e9a71b4d10fd00046204ea**
puts every tick step and connector within the
stated vanishing enlargement. For fixed walks
disjoint from $\partial S$, choose it smaller
than a third of the positive separation. The
additional dual displacement is eventually
smaller than this as well. The closed walk can
be deformed to its physical segments with
all common endpoints moved together. This
preserves mod-two linking, including on a
repeated walk. A collapsing layer interval
is part of that homotopy. Its individual open
sign need not be positive.

[Graph §§1–3](overlap_joint_covariance_graph_dec27.md)
**94b7a370eb5b569bb98d6f5b590e25df6b9037e5**
keeps distinct time layers. For a fixed face
level $t$ and primal coordinate $t+ja$ at a
tie, $j$ is the selected integer offset.
Then
$$
 t+ja<t+a/2\quad\Longleftrightarrow\quad j\le0 .
$$
The opposite side is $j\ge1$. The same comparisons
settle each tangential interval. A primal run
through a dual face has transverse coordinates
strictly off the subdivided boundary levels.
Thus counting on the original face and after
subdivision gives the same parity.

At each end take the small coordinate box of
Surface §2 away from $\partial S$. Every axial
connector samples only coordinates of its two
ends. The auxiliary axial return varies just one
coordinate per run. Each boundary two-face fixes
at least two, so one fixed coordinate on that
run precludes a collision. Its crossing tests
are strict. Subtract the three stabilized parities
from that of the closed walk modulo two. This
gives the actual eventual sign $\epsilon_\gamma$
of each open argument independently of the
auxiliary closing paths.

Actual endpoint signs matter in mixed tests.
For example a raw open product
and its neutral lift on the same path give
$$
  \operatorname{tr}_{\mathbf2}
          ((\epsilon_\gamma W_\gamma)W_\gamma^{-1})
            =2\epsilon_\gamma .
$$
This is invariant under a common endpoint
transformation. A sign on the raw end alone
can change it. Surface (5) keeps the actual
sign, including in such a mixed test. A separate
forest change requires the specified invariance
on the raw arguments. The original signs compose,
subdivide and restrict exactly by (3).

## 3. Limits and checks

[Sewing §1](overlap_joint_schedule_sewing_dec26.md)
**599d8226d8e7f5990d673531c3631825515b9c8b**
keeps the auxiliary links and choices. In
[Fixed limit (1) and §§1–5](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
the whole coefficient converges in variation at
fixed period. After sign stabilization pull back
the given joint Borel array on the named products
and history, leaving all neutral occurrences fixed.
The supremum bound is unchanged as an upper
bound. All repetitions use one original product.

[Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
selects the same finite tie patterns in the
period limit. The finite set of comparisons
is fixed on the lift. No new selection over
Borel functions is required. On the fixed graph
the signs are constant in the smooth test
positions, so derivative costs and the original
tail estimates still apply. The common retained
birth is kept for all polynomial marks. The
microscopic alternative uses only the gauge
experiment of [Microscopic gauge tests §§1–4](overlap_microscopic_marks_graph_dec26.md)
**634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

[Motion §§1–4](overlap_joint_covariance_motion_dec27.md)
**2abc5d845f10834a53ddbcb38f20336ddba59775**
and [Evaluation §§1–4](overlap_joint_covariance_evaluation_dec27.md)
**b05723c06ecd352845b0eed53e1d945ec387f16e**
identify transported graph labels with their
incidences. Carry the endpoint convention and
the surface together. The linked simple loop
has Haar product. For the fundamental trace $X$,
$\mathbf2\otimes\mathbf2=\mathbf1\oplus\mathbf3$
gives $\mathbb E X^2=1$, hence
$\mathbb E|X-(-X)|^2=4$. This is the graph
probability norm. The review covers compact
exact backgrounds only.

I verified the inputs and reran
[Microscopic marks](check_overlap_microscopic_marks_dec26.py)
**04f1a27ec11cecd99e46f902e0acb86c1ab9c626**
and [Joint schedule](check_overlap_joint_schedule_dec26.py)
**5227b80569c55122c7cd6165b709f4c02eb71cb0**,
passing 11 and 13 tests. Independently I checked
93,312 cubical boundary and filling comparisons,
324 rectangles, 108 layer choices and 8,640
connectors at three refinements. On the quaternion
subgroup I checked 65,536 ordered plaquette
identities and 128 raw and neutral comparisons.
These finite controls supplement the analytic
argument.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.
