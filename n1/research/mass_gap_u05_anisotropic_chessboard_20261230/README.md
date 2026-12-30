# From a torus full of fields to one bounded insertion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` ·
XuGap U1.U05 · 30 December 2026 UTC.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`,
independent argument, Lean proof and tests.

[Operator.lean](Operator.lean) proves

```lean
theorem StripBound.chessboard (P : LatticeGap.Programme)
    (E : LatticeDag.FieldNodes.Euclid P) :
    LatticeDag.FieldNodes.Chessboard P E
```

The [leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L39-L49) has exactly
this type at `99e6d7ae646e67eaa47b7527776f901be300a7b6`
and on [`main` after #1978](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/136f4fa8584dda0b7340517d830e67ce3d71c95f/n1/research/lattice_gap_dag_20261229).
The same proof sources also compile on the
[proposed revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1952).
The source imports the original definition. The result
supplies the `chess` field of
[`LatticeLeaves`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L52-L60).
It gives a bound for a **finite sum of states**, including
zero-norm states. A bound on each individual word would
lose cancellations between states.

## What enters

* [`BoundsSplit.Leaves`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L1421-L1427)
  for the massless notes and the comparison with the
  positive trajectory. These include the grid, label
  conventions, grid translations, reflection positivity,
  the filled-cell bound and mass comparison.
* The massless [seam translation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Seam.lean)
  and [`ManyFields`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L25-L37),
  both with the subtraction of the notes.
* [Point functions, translations and reflection
  positivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L184-L214) for the
  continuum selections. The time reflection of a label
  agrees with the continuum adjoint modulo null fields,
  as required by [`AdjointIsReflection`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L21-L23).

All of these are already hypotheses of `Chessboard`.
The bound is [`OperatorBound`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L162-L172),
with its original ordering, common test, arbitrary two
finite sums, translated states and actual square roots
of the real diagonal forms. There is no extra premise
about the size of a torus, number of strips, vacuum
denominators, tie between subtractions or localization
of the state vectors.

## Why two widths matter

A state can extend far in space and time. If the cube
around a repeated insertion had to contain both states,
its volume could grow like the fourth power of their
time span. Taking a root for each insertion would leave
a state-dependent bound.

We first disseminate **time strips**. In the estimate
for a strip filled with copies of the insertion we can
choose its own small transverse width $R$. In a strip
containing an outer state we can choose a different
width and even a different finite label family. Each
outer price is paid once. The volume charge for $M$
insertions in a time strip of width $\ell$ is then
$\exp(C\ell R^3)$ with $\ell\le 2M$. A log-convexity
argument removes the two outer prices, leaving
a constant depending only on the field.

| Step | Argument | Lean endpoint |
| --- | --- | --- |
| Different strips and signed seams | [Finite circle and volume](strips.md) | [`temporal_copies`](BoxCost.lean) |
| Means and order of limits | [Fixed words](limits.md) | [`Pattern.estimate`](Period.lean) |
| Arbitrary sums and sparse powers | [Operator](operator.md) | [`localized`](Timing.lean) |
| Arbitrary compact tests and labels | [Seminorms](smearing.md) | [`all_fields`](LinearCombination.lean) |
| Source pins, checks and independent examples | [Replay](replay.md) | [`verified`](Operator.lean) |

The mathematical starting points are [Operators, Theorem
1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f90ad2b114b46b497965aa566549313e90370a9d/n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L69) and
[§3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f90ad2b114b46b497965aa566549313e90370a9d/n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L263-L344).
The strip argument is an independent implementation.
Work started under #305 before we saw a
[concurrent claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8213332807)
in #1686. The [comparison](comparison.md) checks the two
proofs in a single Lean client, including the proof
merged in [#1980](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1980). This directory
leaves that assignment and the working DAG untouched.
It uses results from the merged
[fixed-mean and test-function library](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/README.md)
at a pinned commit. See [replay](replay.md) for the
precise subset and the draft DAG revision.

## Boundary of the result

This closes the stated implication for every programme.
It does not construct the input estimates for the
interacting theory. In particular proving the full
many-field bound in the original ensemble with the
right normalization, establishing the physical common
selection and proving the point, symmetry and energy
claims remain separate tasks. Neither a mass gap nor
a score change follows from this leaf alone.
