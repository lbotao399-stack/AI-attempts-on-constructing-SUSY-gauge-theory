# Lattice field laws from the original bounds

[Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686)
· adjoint SU(2) · XuGap H1 · 31 December 2026 UTC.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.

**Two inputs in the original sector constructions follow from the
other field inputs.** [`original_facts`](Ordered.lean) proves
[`FieldNodes.LatticeFacts`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L995-L1002)
without assuming continuum translation invariance or continuum
reflection positivity. It also proves the required operator
bound using the existing chessboard argument. See the
[exact list of ten premises](sectors.md).

The distinction between finite and continuum positivity is essential.
The input still includes the **finite lattice estimate** on ordered
fields, along with the comparisons needed to use it. The two
continuum statements apply on the same selections, at the original
normalization, for arbitrary labels.

## Four implications

[`OriginalFields.verified`](Result.lean) proves the conjunction in
[`Claim`](Result.lean). The component types are in
[Components.lean](Components.lean).

| Part | What it gives |
|---|---|
| `Centering` | A positive form for fields with their own means, from positivity at the prescribed centers and bounds for each finite alphabet |
| `Ordinary` | The five continuum reflection clauses for a selection, from the ordinary bounds and the specified point and adjoint assumptions |
| `FromFour` | Fixed-period and limit bounds, a selection and all six field laws, from four ordered estimates, contacts and the listed data |
| `SectorFields` | The field laws in the form used for U18 and U19, including the energy and flux premises of the point estimates |

## Reading the result

1. [Task, dependencies and remaining estimates](task.md)
2. [Two changes of center and the role of a finite alphabet](centers.md)
3. [Half-period exchange, all times and the null space](reflection.md)
4. [The sector interfaces and their current scope](sectors.md)
5. [Five independent checks and failure examples](checks.md)
6. [Lean replay, input sources, verification log and commands](replay.md)

No grade is changed. The
[official completion condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_formal_20261227/COMPLETION.md)
requires the full unconditional theorem and its independent review.
