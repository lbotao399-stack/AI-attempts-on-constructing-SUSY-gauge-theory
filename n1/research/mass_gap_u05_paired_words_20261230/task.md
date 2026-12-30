# Scope of the ordered reflection calculation

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [XuGap H1, U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Regulator `overlap-adjoint-20261205`. Li Botao, operator.
OpenAI Codex GPT-6 `/root`, AI author. Started 30 December 2026 UTC.
Output `n1/research/mass_gap_u05_paired_words_20261230`.

The calculation uses the [input tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/054078e2c41532315882e23cc7970c1adfa3d2df)
that integrated [the twisted vacuum bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2092), through
the [pinned dependencies](inputs.tsv). I first read the task on
[main at this revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d83732595ab018ba6816b558ce3408834911d12a).
The [replay record](replay.md) gives the source digest, build commands
and outputs. The PR records the corresponding output commit.

## First missing estimate

For the [reflection comparison at fixed period](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md#L67-L132)
one needs an auxiliary positive form for products of the original
ordered Majorana fields. In particular the supports must lie
on the correct sides of the comparison plane, the terms with an
odd number of fields need the correct sign, and all entries of a
matrix must come from one positive functional. The auxiliary
gauge integral must include both faces, the actual plaquette collar
and all spin seams. Even the estimate on the uninserted vacuum
does not supply these statements.

The finite part is [proved here](Result.lean). It includes
reflection of the actual smeared polynomials under the four
[coefficient conditions](PhysicalHeat.lean). The application to
[`ReflectionPositiveO`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L88-L98)
is [conditional](comparison.md). The comparison preserves the
physical denominator and does not condition on any invertible
fermion sector.

## Pitfalls and remaining work

* Treating both halves as commuting operators loses the sign when
  an odd reflected product passes the other half. The proof keeps
  the parity operator and uses reversed adjoints. The phase and
  ordering controls in [the finite experiment](check_words.py)
  test this distinction.
* Replacing a product of ordered fields by a globally ordered
  polynomial without removing cross contacts fails at coincident
  sites. The proof first separates the finite supports. It retains
  the contractions within each factor.
* A shift of all smearing functions also acts on the centering
  numbers. Translation invariance of the uncentered functional
  alone cannot be applied to these numbers. The argument uses
  continuity on the tests or a separate comparison of the
  periodic tables.
* The remaining physical estimate is at the scale of the original
  partition function. It requires control of the interacting
  gauge and fermion integrals as the cutoff changes. An exact
  calculation of the heat state at fixed links would identify
  both the new source covariance and the scalar by which the
  gauge weight changes. The joint comparison must control both.

No unconditional physical mass gap, change to a leaf, or score
adjustment is asserted.
