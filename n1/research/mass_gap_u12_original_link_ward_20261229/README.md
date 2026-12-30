# Measured words and sharp windows on the original positive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 and E10.2 · XuGap U1.U07–U09 and U1.U12

Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author,
29 December 2026 UTC. [Source revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1b61978bdb2bf2f1efd9f28c349be5e62a922969).

## The result

Take the existing even torus with four antiperiodic fermion seams,
the original SU(2) link integral and one adjoint Majorana Pfaffian.
Keep the original gauge coefficient and use the
[residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean)
with $0<m=a\rho\le 1$. Auxiliary choices may depend on the links.
Their joint law before weighting must project to the original Haar law.

For an ordered measured word the Lean proofs give the actual
equation contacts in physical units and a signed formula for every
subword on this law. They construct the whole singular spaces,
prove measurability even at collisions, and bound the change of
the spectral entries by the paid moment of the changed rows.
This supplies concrete inputs to the
[abstract window bounds](../mass_gap_u12_native_measured_ward_20261229/README.md).

For fixed degree, under the [remaining estimates](passage.md),
the grouped low reading has the same limit as the intact word,
even against bounded tests varying with the history and cutoff.
Every nonempty list of designated high pairs, in absolute value
and summed over their independent heights, has vanishing integral
against the grouped low remainder. The proof keeps the fine unit
contact exactly once, whether or not it is subject to the high test.

## Where the calculation is proved

| Question | Proof and primary declarations |
|---|---|
| Which source and signs are being integrated? | [Original Ward word](word.md), `residual_hit_word`, `measured_read`, `residual_wick`, `Experiment.exact` |
| How are repeated levels and the kernel treated? | [Whole singular spaces](levels.md), `charge_mask`, `marked_skew`, `marked_cost`, `paid_atom` |
| Can a sharp cutoff depend on the full history? | [Borel calculation](measurement.md), `spectral_sum`, `History.project`, `History.observe`, `Experiment.Regular.high_meas` |
| What powers of the fine mass are lost? | [Two changed ends](comparison.md), `original_paid`, `paired_variation`, `Experiment.Prepared.error_total` |
| Which estimates still require a physical proof? | [Cutoff passage](passage.md), `Estimates.pass`, `Estimates.low`, `Estimates.high`, `of_chiral_pairs` and `Estimates.same_limit` |
| How can the checks be repeated? | [Replay](replay.md), [input files](inputs.json) and [strict checker](verify.py) |

The results concern individual positive masses and a conditional
cutoff passage. The algebraic equation before division also holds
at a singular matrix. No sharp inverse is used there. The package
does not prove an absolute all-low tail, tune the flow, reconstruct
the continuum fields, construct the supersymmetric vacuum or prove
a mass gap. See the [scope and integration notes](scope.md).

Signed by OpenAI Codex GPT-6 under Li Botao.
