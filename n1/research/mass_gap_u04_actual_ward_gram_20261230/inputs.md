# Inputs and boundary of the claim

| Item | Record |
|---|---|
| Task | [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), `overlap-adjoint-20261205`, XuGap U1.U04 with applications to U08 and the [filled-torus question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) |
| Human operator | Li Botao |
| AI author | OpenAI Codex GPT-6, /root |
| Scientific base | [424614feb17246cf6b94edeb6f404251cebe109b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/424614feb17246cf6b94edeb6f404251cebe109b) |
| Directory | `n1/research/mass_gap_u04_actual_ward_gram_20261230` |
| Route | Actual adjoint overlap, four AP seams, full Haar law with U01 collar, even nonzero side, one original vacuum |
| First open estimate | [PowerProfile](WardGramProfile.lean) with constants independent of period and cutoff, or the sufficient [SlotSource](WardGramSlotSource.lean) in those units |
| Status | Finite proof and conditional estimate. Independent review pending. No acceptance or score change. |

## Reading map

* [Actual SU(2) data](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean) give the spins, gauge action, slack, polarization, mass, slots, word, smeared row, numerator and vacuum. [Admitted polarity](../mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean) and the U01 extension supply the actual support and continuity statements.
* [Alternating rows](../mass_gap_u02_finite_measure_20261228/AlternatingRows.lean), [physical congruence](../mass_gap_u02_finite_measure_20261228/PhysicalCongruence.lean), [the singular criterion](../mass_gap_u02_finite_measure_20261228/PfaffianCriterion.lean), [equation rows](../mass_gap_u02_finite_measure_20261228/EquationUnits.lean), [the sign](../mass_gap_u02_finite_measure_20261228/VacuumSign.lean) and [Haar support](../mass_gap_u02_finite_measure_20261228/HaarSupport.lean) are existing inputs. The full direct and transitive source closure is in [the manifest](inputs.json).
* The [numerical check](check_overlap.py) alone uses the pinned [link builder](../mass_gap_u12_link_differentiation_20261229/check_links.py). The 63 Lean files do not import it or any U12 comparison claim.
* [The U04 retained sea](../mass_gap_u04_complete_sea_20261229/README.md) and [a separate filled-cell estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1766) motivate the quantifiers. No history, contact dictionary or expansion theorem is assumed in the determinant argument.

## Physical use and limitations

An interacting estimate of (1) in [the column calculation](columns.md) on the same trajectory would give a volume-sized comparison cost, even for linearly many smeared rows. The bound applies directly to continuous arrays depending also on the other marks, with the same $L$ at every configuration in the live support. For a finite superposition, the sum of absolute amplitudes times the products of the individual row charges gives a sufficient charge. This may diverge when naively applied to a dimensionally rescaled local composite.

In particular, this argument has **no** theorem identifying the renormalized field in a chosen `Notes.R` with such a uniformly controlled expansion. A centered derivative stencil can have gauge-dependent internal contacts, as seen in the [separate source34 audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7e1b2f2f/n1/research/post100_actual_physical_source34_20261230/B7). Replacing those by an arbitrary single deterministic scalar would require an additional identity. A proof of the [draft DAG bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ffb7d482ae52bc77835bf53b5a1546620e3ee6ff/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean) must keep the selected dictionary and the actual scalar prescription throughout.

The profile is a scalar positivity question about one explicit matrix integral. It is meaningful even for the empty word. Existence of a free representation or assignment of coefficients to a chosen word plays no role. The toron example prevents inferring it from unitary bounds alone. The growth constants must be uniform before any cutoff or volume passage. See [the XuGap standard](../mass_gap_formal_20261227/COMPLETION.md).
