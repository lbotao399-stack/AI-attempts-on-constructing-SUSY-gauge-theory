# Heat comparison task

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [XuGap H1, U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
regulator `overlap-adjoint-20261205`. Li Botao, operator.
OpenAI Codex GPT-6 `/root`, AI author. Started 30 December 2026 UTC.
Output `n1/research/mass_gap_u05_heat_identity_20261230`.

I read the [initial tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a8b6b01cd1c29c0b9d8a0c4f28c129ee6ec0383d)
and used the [integration of the paired words](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3)
from [PR #2148](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2148) as the immediate mathematical input.
[The loader](inputs.py) takes its earlier dependencies from their
original pinned Git objects. See [replay](replay.md) for the checked
closure and the PR for the output commit.

## First missing estimate

For the [comparison on the reflection plane](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md#L67-L132),
a positive matrix of ordered heat readings is available under the
[coefficient hypotheses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/PhysicalHeat.lean).
It remains to compare those readings with the physical sharp
overlap functional, including all inserted sources. The first
question is what the heat state measures at fixed $U$, including
strata with zero overlap. The second is how sharply one can
quantify the difference, relative to the physical normalization.

The [joint theorem](Result.lean) identifies both the soft operator
and the full scalar. It controls replacement of the operator
and reduces the remaining change of link weight to an integrated
connected insertion. The [conditional application](comparison.md)
concerns the ordered notes in [the DAG](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L88-L98).
It requires the conventions and coefficient data for those notes.

## Failed shortcuts and next estimate

* Inverting the fermion kernel and multiplying by its Pfaffian
  later leaves a hole on singular strata. The proof recurses from
  the top coefficient and uses no inverse of the overlap operator.
* An ordered source at nonzero mass needs a degree factor **before**
  the contact subtractions. Scaling the final contact polynomial
  changes its lower degree terms.
* Exponential convergence in the Wilson matrix norm alone gives no
  estimate for the scalar. Its logarithm has an extensive term
  proportional to heat time. Vacuum normalization after integration
  cannot cancel a field-dependent tilt point by point.
* A uniform bound on a sum of absolute site responses would suffice
  in several variants, but could discard the cancellations needed
  for reflection. The signed directional test avoids that expense.
  One next step is to absorb terms supported wholly within either
  half into the reflected factors. This would leave the response
  of terms meeting the interfaces, with the range tail still
  charged at the original endpoint.

No comparison estimate for the resulting continuum path, general
reflection positivity of the sharp finite-cutoff action or
unconditional U1 completion is claimed.
