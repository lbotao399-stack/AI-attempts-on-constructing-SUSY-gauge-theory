# Transferring the residual-mass bilinear with six ordered tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2 ·
XuGap U1.U04, U1.U05, U1.U16 and U1.U17 research.
This also addresses the [questions on the lattice proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8210494141),
in particular questions 3–5. Li Botao, human operator.
OpenAI Codex GPT-6 `/root`, AI author. 30 December 2026 UTC.

An estimate for every fixed renormalized word leaves
an issue for the bare plus bilinear. Its coefficients
change with the regulator. The inverse of a renormalization
matrix might grow without limit. We work in the six-dimensional
space detected by the lowest gauge singlets, and recover the
preimage of **one target** by physical readings in that space.

## Results

The lattice leaves below have the types at
[the pinned DAG revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229).
They are independent of later changes to its working branch.

* [Six tests](Criteria.lean). Given the free limit, one can
  choose six ordered tests for each selected ordinary limit.
  This choice precedes the auxiliary data. Under the
  [bounds](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Root.lean) and
  [common renormalization conditions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Prescriptions.lean),
  the whole [`MassZero` leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean) is equivalent
  to comparison of the centered bare insertion in these
  six two-point functions. It is also equivalent to
  convergence of the two systems to the same physical
  direction. See [tests](tests.md).
* [Proportional coefficients](Either.lean). There is an
  alternative to measuring the six differences. At weight
  six require the two leading maps to agree up to a real
  unit tending to one at each late period. For **any**
  proposed witness in `PlusInA` we prove the assertion in
  both directions with actual iterated limits. This argument
  uses the ordinary comparison, bounds and free limit and
  does not require a named positive-mass plus field.
  [Slots](slots.md) keeps the factor $(1-m)^{-1}$ for
  two physical gluino letters and explains what has to be
  common between the two choices of fields.
* [Joint choice](Regulators.lean). Symmetrization and gluing
  can preserve that relation with two different spaces of
  null fields. The prescriptions may disagree at arbitrarily
  many early cutoffs as the period changes. The comparison
  of their subtractions is required at the first weight
  only. [Maps](maps.md) specifies the order of choices.
* [Small torus](Carried.lean). The pair transfer
  `PlusCarried` uses only the ordinary-word part of
  `MassZero`, the existing field, kernel and separated-word
  assumptions, and `NullInP`. It does not assume the
  bare-insertion part. [Common selection](Limits.lean)
  proves `PeriodicLimits` from the bounds, keeping one pair
  of subsequences for all separated words.
  See [periods](periods.md).
* [Scalar changes](CommonBounds.lean). The uniform
  mass comparison can use exact means. Under the local
  hypotheses in [scalar](scalar.md) the same holds for
  `FilledCells` and `ManyFields`, without a new inverse
  separation power. The two cutoff quantifiers remain
  different. [Reflection](reflection.md) treats positivity
  with cutoff-dependent scalar changes, a torus lift and
  the passage from a link plane to the coordinate plane at
  a fixed period.
* [Low weights](Seven.lean). The classical quotient has
  no free kernel through weight seven. The rank inequality
  in `FieldEquations` need only be supplied from weight
  eight on. This part uses no renormalization estimates.
  See [labels](labels.md).

## Exactly what remains conditional

[Conclusion](Conclusion.lean) proves two **implications**
with conclusion [`LatticeGap.Final`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Final.lean)
by applying the pinned [`final_of_leaves`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Root.lean).
Read the arguments of `Claim` or `ViaSlots` for the full
premise list. [Remaining](Remaining.lean) reconstructs the
eleven `XiLeaves` from seven retained clauses, the stated
upstream assumptions, a choice of the name of the field
and the comparison criterion. In particular the Ward,
twisted-pair, periodic bound and locality hypotheses,
the null transport and the common short-distance expansion
remain. Fixing the name of the normalized field requires
the other equations with that **same** name.

None of this supplies the underlying hierarchy, the
physical short-distance limit, the needed energy and
sector construction, or all remaining lattice hypotheses.
It does not prove an unconditional theorem for the
interacting lattice law. Neither the official XuGap rubric
nor its diagnostics change. [Replay](replay.md) gives the
two source revisions, build and kernel checks, finite
tests and scope.
