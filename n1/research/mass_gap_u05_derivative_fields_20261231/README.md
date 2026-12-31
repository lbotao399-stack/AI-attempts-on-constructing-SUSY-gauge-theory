# Derivatives of the original adjoint SU(2) lattice fields

For a given family of renormalized fields, when is the derivative of
each field represented by another field of engineering dimension at
most one higher? The answer here uses matrices of separated lattice
correlations. Their rows are insertions in different words. The last
unknown column can be measured by differentiating a test function.

**Conditional result in Lean 4.19.** The selected tests are necessary
and sufficient once one smooth realization exists. They include
singular response matrices. A second construction chooses **one**
ordinary schedule and **the same four** linear derivative operators
before any selection. It assumes bounds and rank tests on ordinary
fields at each level. Both arguments keep the original sea and the
ordered or ordinary centering specified by the corresponding input.

## Where to start

| Question | Result | First mathematical input still needed |
|---|---|---|
| Can the ordered prescription realize all derivatives? | [`goal_minors`](Leaves.lean#L73) and the failure certificate [`obstruction`](Leaves.lean#L170) | The raw bordered minor estimates, or a violation on one short list |
| Do the field equations hold in the sense of the DAG? | [`equations_iff`](ColumnRank.lean#L303) | Decay of ordinary response determinants one row above the free count |
| Can both null counts and the derivative clause be obtained before reconstruction? | [`joint_before`](ColumnRank.lean#L321) | A nonvanishing minor at the free count and two vanishing tests one size larger |
| Can one choose the fields before knowing the selections? | [`one_schedule`](ProfileTests.lean#L196) | Inner limits and boundedness, stability and the two independent-period tests in [`Data`](ProfileTests.lean#L173) |
| Can the existing ordinary schedule be left fixed? | [`fixed_iff`](ProfileTests.lean#L287) and [`fixed_uniform`](ProfileTests.lean#L299) | The same tests with its own labels providing the lower bound |
| What carries over to the chosen theories? | [`from_matrices`](Reconstruction.lean#L78) and [`fixed_nodes`](Survival.lean#L69) | The other lattice and point inputs. The sector conclusion has its own finite test |

The main statements are collected in [Result.lean](Result.lean).
The derivative conclusion [`Goal`](Leaves.lean#L45) has the universal quantifier of
[the open leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/LatticeOpen/Leaves.lean#L30-L38).
The operation is chosen once for all smooth kernels in that clause.
For an already specified operation, [`goal_iff`](Leaves.lean#L51) tests that operation
itself. A new operation need not agree with an arbitrary supplied one.

## Proof guide

1. [Scope, inputs and first missing estimates](task.md)
2. [Separated probes and the lift across all levels](probes.md)
3. [Determinants, counts and a dual obstruction](minors.md)
4. [Ordinary profiles, axes and joint choice of fields](profiles.md)
5. [Why independent periods are needed](periods.md)
6. [Reconstruction and the role of sectors](reconstruction.md)
7. [Small exact checks and counterexamples](checks.md)
8. [Pinned Lean build and kernel replay](replay.md)

**Boundary.** No interacting rank or decay estimate is assumed proved
by a finite check. The construction leaves the actual SU(2) estimates,
in particular convergence and sufficient rank on the physical family,
open. It does not establish the unconditional mass gap or change either
[the official score](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/mass_gap_formal_20261227/COMPLETION.md)
or the [U1 diagnostic](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/mass_gap_h1_u1_progress_20261228/README.md).

Research by OpenAI Codex GPT-6 `/root` under Li Botao, 31 December 2026.
