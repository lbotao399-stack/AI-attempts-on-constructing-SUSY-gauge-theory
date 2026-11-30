-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- A comparison of two unnormalized fine densities survives every October output. -/
theorem vacuum_odds_push_le {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (h : S.IsKernel β G) (A B : Config G f → ℝ)
    (ha : Integrable A (prior G f)) (hb : Integrable B (prior G f))
    (r : ℝ) (bound : ∀ U, A U ≤ r * B U) (V : Config G c) :
    S.push β A V ≤ r * S.push β B V := by
  have ha' : Integrable (fun U => S.density β U V * A U) (prior G f) :=
    S.push_slice h V A ha
  have hb' : Integrable (fun U => S.density β U V * B U) (prior G f) :=
    S.push_slice h V B hb
  unfold StepData.push
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_mono ha' (hb'.const_mul r) fun U => by
    simpa only [mul_left_comm (S.density β U V) r] using
      mul_le_mul_of_nonneg_left (bound U) (h.positive U V)

/-- Conditioning both pushed densities on the same nonnegative mark preserves
the ratio bound when the marked reference mass is positive. -/
theorem vacuum_odds_mark {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B M : X → ℝ) (r : ℝ) (nonneg : ∀ x, 0 ≤ M x)
    (ha : Integrable (fun x => M x * A x) μ)
    (hb : Integrable (fun x => M x * B x) μ)
    (bound : ∀ x, A x ≤ r * B x) (pos : 0 < ∫ x, M x * B x ∂μ) :
    (∫ x, M x * A x ∂μ) / (∫ x, M x * B x ∂μ) ≤ r := by
  apply (div_le_iff₀ pos).mpr
  rw [← integral_const_mul]
  exact integral_mono ha (hb.const_mul r) fun x => by
    simpa only [mul_left_comm (M x) r] using
      mul_le_mul_of_nonneg_left (bound x) (nonneg x)

#print axioms vacuum_odds_push_le
#print axioms vacuum_odds_mark
end OctoberRecovery
