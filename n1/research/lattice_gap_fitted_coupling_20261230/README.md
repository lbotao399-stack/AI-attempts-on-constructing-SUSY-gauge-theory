# U03 corrections from a single recursive trial history

[Issue #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8229148193) · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap C16, U1.U03, input to the group 4 coupling estimates.
Operator `chidafenxiaogui-alt` with OpenAI Codex (GPT-6), 30 December 2026 UTC.

## Result

Take any depth $N$, period, real center vector $c$, radii $r$ and
one [U03 trial source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/18d7a830358f7ff2000460fe08fa192d3bf68301/n1/research/mass_gap_u03_actual_scalar_log_offset_dec29/ActualStationaryTrialHistory948.lean)
$T$. Write $B_j=\{b:\lvert b_s-c_s\rvert<3r_s\ \text{for}\ s>j\}$.
Suppose the **one-step** hypotheses of [the proof](proof.md) hold on the
startup and local reset domains. For every $0\le j<N$ the actual
`T.delta` then satisfies

$$
\lvert\Delta_j(b)\rvert\le d_j,\qquad
\Delta_j(\bar b)=\overline{\Delta_j(b)} \quad(b\in B_j).
$$

It is holomorphic along every path in $B_j$ with holomorphic finer
coordinates. The allowance is the local one at $j$, with no depth or
site count factor. At the scales of the notes the allowance is
$C/S_{x+j\ell}$ with $C=H+G/\kappa_0$ under the two uniform local
read bounds. Neither a fitted packet nor a full-tail correction law
is an input to these conclusions.

A separate corollary applies to compatible holomorphic fits. The arrays
themselves then remain admissible and holomorphic on the displacement
disk. The physical step uses the same reset as the trial, including for
a packet with a different extension off the trial box.

## Where to check

| Question | Lean source and declarations |
| --- | --- |
| Does the uniform cost retain the order of anchor summation? | [Series](FittedCoupling/Series.lean) · `anchor_budget`, `bounded_lists`, `label_holomorphic` |
| Are affine tests enough on an open chart? | [Lines](FittedCoupling/Lines.lean) · `radial_cost`, `test_of_lines` and [Readings](FittedCoupling/Readings.lean) · `Labels.ofLines` |
| Which two reads, signs and costs are used? | [Placements](FittedCoupling/Placements.lean) · `paired_delta`, `paired_zeros` and [Scales](FittedCoupling/Scales.lean) · `scale_price`, `fromLocalCosts` |
| Where are the step assumptions? | [Paths](FittedCoupling/Paths.lean) · `Entry` and [Boxes](FittedCoupling/Boxes.lean) · `LocalArrays`, `Schedule` |
| Where does the induction stop? | [Flow](FittedCoupling/Flow.lean) · `state_tracks`, `input_tracks`, `delta_tracks` |
| Can a packet extend by zero? | [OnBox](FittedCoupling/OnBox.lean) · `same_solution` |
| Does this use the merged recursion? | [Trial](FittedCoupling/Trial.lean) · `Presents`, `presents_follows`, `correction_point`, `correction_line`, `uniform_price`, `physical_states` |

## Scope and reproducibility

Scientific input [18d7a830358f7ff2000460fe08fa192d3bf68301](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/18d7a830358f7ff2000460fe08fa192d3bf68301), with [the source pins](UPSTREAM.tsv) and [verification instructions](replay.md).
The [optional client](DRAFT.md) supplies `TrialCorrection` in
[#2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) at a separately pinned head.
The main build has no imports from that PR.

These are conditional mathematical results. They still need the physical
startup and reset expansions, local bounds, admissibility and identification
with the generated regular and forced arrays on every required lattice.
No claim of `CouplingRate` for an existing physical disk, of an energy or
partition estimate, a closed U03, or a mass gap follows. The DAG leaf list
and score remain unchanged.
