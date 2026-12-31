# Translations and time reflection on the selected limit

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
XuGap U1.U05 · 31 December 2026 UTC.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.

**The translation result is independent of the reflection estimate.**
For every lattice programme, point kernels satisfying the repository's
point clauses already satisfy its translation clause. The proof works
at every tuple of distinct points, including points at equal Euclidean
time. At the smeared level it needs only the iterated limit.

**The reflection result is conditional.** Starting from the
[massive estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/README.md), all five clauses of
[`FieldNodes.ReflectionClauses`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L153-L159)
hold on every matching selected limit when the indicated hypotheses
on the kernels and adjoint hold. In particular a fixed positive word
has a bound for **every** forward time translate. The proof uses the
other end of the finite period as well as the plane at time zero.

## Theorems

[`TimeForms.verified`](Result.lean) packages four statements.

| Statement | Input | Output |
|---|---|---|
| [`TranslationTest`](Components.lean) | `LimitIs` for smeared words, or `PointFunctions` for a programme | Common real shifts leave ordered words, respectively distinct-point kernels, unchanged |
| [`Construction`](Components.lean) | Grid, massive face hypotheses, pointwise agreement with the ordinary fields, point functions, rotations and the adjoint modulo null labels | Translation and reflection on all selections. The additional filled-torus bound gives existence of a selection |
| [`Shared`](Common.lean) | Grid, face hypotheses and the filled-torus bound | One pair of subsequences for the ordered fields, positive matrices on all axes and conditional reflection clauses on the same limit. Matching ordinary representatives use the same subsequences |
| [`Transfer`](Components.lean) | Grid, face hypotheses, mass comparison with exact means, contact agreement, a selection at zero mass and the point data | Both point translation and all reflection clauses for that selection |

The construction does not assume pointwise equality of the
chosen adjoint with the lattice adjoint. Their difference may
be a null label.

## Proof guide

1. [Scope and hypotheses](task.md) and [the two limits](limits.md).
2. [Rounding and uniqueness](translations.md).
3. [The seam and the trace](seam.md).
4. [Boundedness at large time](endpoints.md).
5. [Reality, null fields and descent](descent.md).
6. [Finite checks](checks.md) and [kernel verification](replay.md).

No assertion here supplies the interacting interface estimate,
the point kernels, contact agreement or the unconditional mass gap.
The official and diagnostic rubrics are unchanged.
