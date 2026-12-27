# Scientific review of measured evaluation on joint tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I previously reviewed
Measured columns, Cells and Motion.

**ACCEPT [Evaluation §§1–4, (1)–(4)](overlap_joint_covariance_evaluation_dec27.md)**
at **b05723c06ecd352845b0eed53e1d945ec387f16e**
for the physical domain specified there.
The fifteen proof inputs match disk and
**a208da28a681ffc6dc5f5c2a64563ac7070ff8c6**.
The ten preceding this branch match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked Proposition 118.6 and Lemma 118.7 on
pp. 954–955 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
They retain shared variables in the ordered insertion.
Assume the cited estimates of §§7–16 and 118–120
and the adjoint schedule inputs. Keep the massless
SU(2) adjoint Majorana overlap, periodic fundamental
links, four antiperiodic spin axes, zero angle,
trivial imposed center, all saturated terms and
the single original vacuum denominator.

## 1. Scope and source signs

[Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**,
[Joint scope §§1 and 5](overlap_joint_schedule_scope_dec26.md)
**156c5f6d570fb5506a0521694fd11b3a11244119**
and [Hierarchy review §3](overlap_schedule_review_claude_dec26.md)
**3d19e0b78335123c5b99584c9952d0ee784074d5**
fix the important restriction. Every polynomial mark
uses the common retained start $t(N)$, even on
sublists. The polynomial marginal agrees with the
microscopic limit. No independent microscopic
composite in a mixed word is required here.
The observation of the integration history is absent.

For [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
and [Table (1)–(3)](overlap_joint_schedule_table_dec26.md)
**e740066ac9bbe1c41b68ec70286c9397fefc5486**
expand every bounded row in its fixed coordinates.
Apply the same substitution to both arguments of
the polarized equation subtraction. The mixed entry
occurs once in equation-first order and the skew
ordinary form has its half. The sign converting
to field order on $b$ measured odd labels is
$(-1)^{b(b-1)/2}$. Moving the measured letters
to the left preserves their internal order. With
$p$ other odd letters the full conversion differs
from the two separate conversions by $(-1)^{bp}$.
This is one for every surviving measured block.

[Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
therefore gives Evaluation (2) on tensor products,
with the graph integral taken once on the full
array. [Products §§2–5](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
preserves the parity of an ordered polynomial
cluster. Moving a measured odd letter across
its output costs exactly the product of the
signs for the input letters. For a noncontiguous
cluster include its own initial shuffle on both
sides. Scalar substitutions require even parity.
This retains the entire polynomial prescription,
including contacts across groups.

## 2. Smooth order and support

Take $p$ polynomial positions here, $q$ measured
positions and the separate order $m$ of Volume (2).
For $q>0$, at frequency $n$ in the measured variables
integrate by parts $(m+4)q+2$ times in a largest
component when $n\ne0$. Taking up to $k$ polynomial
derivatives costs total order $k+(m+4)q+2$.
After multiplication by the mode cost the power is
$$
            mq-(m+4)q-2=-4q-2 .
$$
The maximum-norm shell of radius $j\ge1$ has size
$$
 (2j+1)^{4q}-(2j-1)^{4q}\le 8q(3j)^{4q-1}.
$$
The shell bound is $C j^{-3}$. Handle the zero
mode by direct integration. The estimates are uniform
in the graph argument. The series converges absolutely
in each $C^k$ and for $q=0$ the cost is just $k$.

[Translations §3](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
uses $k=(m+4)p+2$ on a joint polynomial test
when $p>0$. For $p,q>0$ composition thus costs
$(m+4)(p+q)+4$ derivatives. The direct Volume (4)
bound uses $(m+4)(p+q)+2$. Both suffice for
the smooth tests at issue. Expand in all positions
for a common tensor approximation, retaining the
Borel graph coefficients. Higher derivatives give
convergence in both required seminorms. This proves
(2) with no factorization of a Borel coefficient.

At a polynomial position outside the compact
projection the measured section vanishes in
a neighborhood. Differentiation, evaluation on
polynomial diagonals and compact scalar integration
commute with the absolutely convergent expansion.
For [Limits (11)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**
the weight $(1+|x|)^{4p+2}$ on the polynomial
positions passes through the measured evaluation
with the measured box fixed. The same argument
applies to each Schwartz weight. The constants
for discarded row tails carry the tail norms of
[Motion §3](overlap_joint_covariance_motion_dec27.md)
**2abc5d845f10834a53ddbcb38f20336ddba59775**
on the common fixed observation space.

## 3. Distinct orientations and reflection

Take the minimum positive distance between the
finitely many compact measured regions, including
all paths, stencils, cells and coefficient arguments.
Use disjoint open neighborhoods of radius less
than a third of this distance. A single sufficiently
large refinement $l$ serves the entire finite list.

* [Graph §§1–3](overlap_joint_covariance_graph_dec27.md)
  **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**
  retains all endpoint layers and inversions inside
  each region. No two regions share an interval.
* [Cells §§2–4](overlap_joint_covariance_cells_dec27.md)
  **c97997802f0e42f8f3f861d6c1ad1acb042ef834**
  keeps the extra ray anchors and displaced
  connectors in the corresponding neighborhoods.
  Every mixed entry between regions has empty
  position intersection.
* [Births §§1–4](overlap_joint_covariance_births_dec27.md)
  **0b341b33655da0de457fce1398ceb32b869fe49e**
  fits the original cells of width $w_l$ inside
  each small displaced cell, uniformly in the
  orientation. Their labels are distinct across
  regions. Frame cancellation takes place inside
  each region before graph projection. There is
  no cross birth.

At each fixed $l$ take the cutoff and then selected
period limit with the full polynomial list.
The measured exponential splits into even forms
on the separate regions. Every group with an odd
measured block gives zero. Otherwise all shuffles
of a whole measured block past earlier polynomial
letters have positive sign. Together with the
independent Haar intervals this proves (4).
Telescope the product of the measures on their
fixed graphs. Each term costs the variation error
of one factor times the uniformly bounded variations
of the others. Hence refinement preserves equality
against bounded joint arrays. Finish by the smooth
bounds and row truncation. No separation of the
polynomial positions has entered.

For [Grid halves §§1–4](overlap_joint_schedule_halves_dec26.md)
**9488b30ffc1686bfc4ad72498be5cf0289237307**
and [Offsets (4)](overlap_joint_schedule_offsets_dec26.md)
**bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**
reflect actual sites and paths. In the image
basis [Measured columns (2)](overlap_joint_covariance_local_dec27.md)
**f313563a52e2686f529c1ac126859c21336d48d8**
transports the plane projection and the four
residual species with their full Gram pairing.
For the proper spin matrix $S$, charge matrix
$C$ and normal Clifford generator $\gamma_\mu$
of Motion §4 the conjugated antilinear test
has matrix
$$
 S^{-T}(C\gamma_\mu)\overline{S^T}
      =C S\gamma_\mu S^{-1}.
$$
This depends only on the transported normal.
Both spin lifts give the same matrix. Reversing
the normal gives one minus per odd measured
letter and thus preserves every nonzero block.
On $2j$ measured odd letters reversal gives
$(-1)^{j(2j-1)}=(-1)^j$, canceling the negative
conjugate on each of the $j$ pairs. This establishes
the image rule for the measured integral. It makes
no assertion of oblique positivity of the remaining
polynomial functional or of factorization for
touching measured supports.

## 4. Finite checks

I verified the input objects and reran
[Schedule](check_overlap_schedule_dec26.py)
**622ade08b9a5405a1f8c9ebf5dc216ad551d5d27**
and [Joint schedule](check_overlap_joint_schedule_dec26.py)
**5227b80569c55122c7cd6165b709f4c02eb71cb0**.
Both passed all 13 tests. My independent finite
checks covered 176 conjugated spin lifts,
1,644 reversed shuffles, 28,916 three-group
sign comparisons, 48,824 ordered cluster
substitutions and 12,540 derivative and shell
checks. The limit arguments use the analytic
hypotheses above.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.
