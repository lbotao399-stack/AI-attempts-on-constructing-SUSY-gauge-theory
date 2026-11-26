-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson
variable {c f : Side} {S : StepData c f} {G : Gauge} {β : ℝ}

/-- Quadratic loss for any real trial value on one outgoing configuration. -/
theorem push_square_loss (h : S.IsKernel β G) (W A : Config G f → ℝ)
    (hw : Integrable W (prior G f)) (ha : Integrable (fun U => W U * A U) (prior G f))
    (hq : Integrable (fun U => W U * (A U)^2) (prior G f)) (V : Config G c) (b : ℝ) :
    S.push β (fun U => W U * (A U - b)^2) V =
      S.push β (fun U => W U * (A U)^2) V -
      (2*b) * S.push β (fun U => W U * A U) V + b^2 * S.push β W V := by
  have hw' := StepData.push_slice h V W hw
  have ha' := StepData.push_slice h V (fun U => W U * A U) ha
  have hq' := StepData.push_slice h V (fun U => W U * (A U)^2) hq
  simp only [smul_eq_mul] at hw' ha' hq'
  unfold StepData.push
  simp only [smul_eq_mul]
  calc
    _ = ∫ U, (S.density β U V * (W U * A U^2) -
          (2*b) * (S.density β U V * (W U * A U))) +
          b^2 * (S.density β U V * W U) ∂prior G f := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun U => by ring)
    _ = _ := by
      have hadd := integral_add (hq'.sub (ha'.const_mul (2*b))) (hw'.const_mul (b^2))
      simp only [Pi.sub_apply] at hadd
      rw [hadd,
        integral_sub hq' (ha'.const_mul (2*b)), integral_const_mul, integral_const_mul]

/-- The signed numerator divided by its positive envelope is the least-squares prediction. -/
theorem ward_loss_decomposition (h : S.IsKernel β G) (W A : Config G f → ℝ)
    (hw : Integrable W (prior G f)) (ha : Integrable (fun U => W U * A U) (prior G f))
    (hq : Integrable (fun U => W U * (A U)^2) (prior G f)) (V : Config G c)
    (hv : 0 < S.push β W V) (b : ℝ) :
    let m := S.push β (fun U => W U * A U) V / S.push β W V
    S.push β (fun U => W U * (A U - b)^2) V =
      S.push β (fun U => W U * (A U - m)^2) V + S.push β W V * (b - m)^2 := by
  dsimp only
  rw [push_square_loss h W A hw ha hq V, push_square_loss h W A hw ha hq V]
  field_simp [hv.ne']
  ring

#print axioms push_square_loss
#print axioms ward_loss_decomposition
end OctoberRecovery
