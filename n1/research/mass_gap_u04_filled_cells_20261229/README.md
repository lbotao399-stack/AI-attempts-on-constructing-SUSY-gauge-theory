# Filled cells and the undivided adjoint lattice integral

**Result.** For a prescribed bound on the number of fields per cell,
the root estimates below and the marked expansion give **one finite
base independent of the cutoff and of the number of cells**.
In [FilledUniform](FilledUniform.lean), `XuGap.Filled.uniform` yields

$$
 e^{-u_t}\left|
 \int dU\,g_\beta(U)\,{\cal B}_{U,m}
       \left(\prod_{j=1}^{k}
       [\,\operatorname{smear}_{i,N}(V_j,f_j;U)-c_j1\,]\right)
 \right| \ \le\ K^{M^4},\qquad k\le k_0 M^4.
$$

Here $M$ is the number of cells along one side. The product is
ordered. The scalar $u_t$ is the unmarked normalization removed at
a fixed terminal level $t$. The $c_j$ are the prescribed numerical
subtractions. The [literal numerator](FilledLattice.lean) uses
the draft's `Renormalization.smear`, its ordered free-algebra product,
the U01 gauge density, the actual Berezin map, and full link measure.
It is integrable. No division by the vacuum, conditioning on an
index class or independence of physical links occurs in this estimate.

[The exact B6 result](leaf.md) also reaches the divided `FilledCells`
statement at mass zero. It uses the same unmarked scalar for the
lower bound on the vacuum and the local estimates for the words.
The cutoff onset in this result is uniform over all filled words at
each specified period. The [periodic count](FilledPeriodic.lean)
allows a half-spacing shift of the root without narrowing the cells.

**What is proved and what remains.** This is a conditional estimate
on those integrals. The scale induction, change of radii, summation
over all groups, summation over all extraction scales, noncommuting
coefficient bound and reference integration are Lean proofs. The
[marked representation](FilledNumerator.lean) for the proposed
physical prescription remains to be proved. In particular we do not
have a trust-zero proof of the single-set column estimate or of the
one-step labelled integration. The exact statement of the assumptions
is important, since a fixed-list estimate with constants depending on
the list cannot give this theorem by repetition.

| For this part of the argument | Start here |
|---|---|
| Original B6 leaf, allowed words and the shifted-wall question | [DAG interface](leaf.md) |
| Which November equations are used, and where the adjoint work begins | [Source guide](sources.md) |
| Cost of one original set through a full torus | [Proof and constants](proof.md) |
| Data still needed on the original links | [Interface for the lattice proof](bridge.md) |
| One label per group, $t=0$, full singleton subtraction | [No additional scalar budget](FilledSeparated.lean) |
| Allow the period threshold to depend on the fields | [Common selection on a tail](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/633f067cc34ea11133f5434e19d1e812aaa148f0/n1/research/mass_gap_u05_common_schwartz_selection_20261229/CommonLate.lean) |
| Pinning, exact tests and Lean replay | [Verification](replay.md) |

This supplies the deterministic part of
[Limits §3 (2)–(7)](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md#3-a-bound-independent-of-the-number-of-groups),
before the chessboard argument. The constant is chosen before the period.
The order of limits permits a representation only for all sufficiently
large cutoffs at each fixed period. The theorem leaves both the scale
of the vacuum and the choice of the renormalization untouched.

## Record

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, XuGap U1.U04, physical adjoint overlap
route. This addresses the [filled-cell question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8201877543)
and [later clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8202837138).
Inputs from main `8056191a037cfd2c2f358d55cadba4628fac0b29`,
[the draft](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1713)
at `5e0a80ac9646c4de27b73fde7bcdbe25926dc53e`,
[the exact DAG interface](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ffb7d482ae52bc77835bf53b5a1546620e3ee6ff/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean)
at `ffb7d482ae52bc77835bf53b5a1546620e3ee6ff`
and [the finite word lemmas](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1741)
at `633f067cc34ea11133f5434e19d1e812aaa148f0`.
Li Botao, operator. OpenAI Codex GPT-6 /root, AI author.
29–30 December 2026 UTC. Output in this directory.
No change to any grade, target, acceptance record or source hypothesis.
