-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History

/- Finite signed densities in a fixed Banach space of original source coefficients.
   The measure and the gauge kernel are those of the October submission. -/
set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview

open MeasureTheory Lattice Wilson RG
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {c f : Side} {S : StepData c f} {G : Gauge} {β : ℝ}

/-- The original positive gauge step contracts the integrated norm of any
 signed source-density difference. No sign condition on either density. -/
theorem push_signed_distance (h : S.IsKernel β G) (F B : Config G f → X)
    (hF : Integrable F (prior G f)) (hB : Integrable B (prior G f)) :
    (∫ V, ‖S.push β F V - S.push β B V‖ ∂prior G c) ≤
      ∫ U, ‖F U - B U‖ ∂prior G f := by
  let D := fun U => ‖F U - B U‖
  have hD : Integrable D (prior G f) := (hF.sub hB).norm
  calc
    _ ≤ ∫ V, S.push β D V ∂prior G c := by
      apply integral_mono ((StepData.push_integrable h F hF).sub
        (StepData.push_integrable h B hB)).norm (StepData.push_integrable h D hD)
      intro V
      change ‖S.push β F V - S.push β B V‖ ≤ S.push β D V
      unfold StepData.push
      rw [← integral_sub (StepData.push_slice h V F hF) (StepData.push_slice h V B hB)]
      calc
        _ ≤ ∫ U, ‖S.density β U V • F U - S.density β U V • B U‖ ∂prior G f :=
          norm_integral_le_integral_norm _
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with U
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h.positive U V)]
          rfl
    _ = _ := StepData.push_integral h D hD

/-- Iterate through the actual selected pure history, keeping the input
 source fiber and both physical normalization factors fixed. -/
theorem history_signed_distance (A : History G) (N p : ℕ)
    (F B : (m : ℕ) → Config G (A.S.side m p) → X)
    (hF : ∀ m, m ≤ N → Integrable (F m) (prior G (A.S.side m p)))
    (hB : ∀ m, m ≤ N → Integrable (B m) (prior G (A.S.side m p)))
    (sF : ∀ m, m < N → F m = (A.levels.clock.op m p).push (A.β N p (m+1)) (F (m+1)))
    (sB : ∀ m, m < N → B m = (A.levels.clock.op m p).push (A.β N p (m+1)) (B (m+1)))
    (m : ℕ) (hm : m ≤ N) :
    (∫ V, ‖F m V - B m V‖ ∂prior G (A.S.side m p)) ≤
      ∫ U, ‖F N U - B N U‖ ∂prior G (A.S.side N p) := by
  induction hm using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih =>
    rw [sF k hk, sB k hk]
    exact (push_signed_distance (A.levels.transition_mass ..) _ _
      (hF (k+1) hk) (hB (k+1) hk)).trans ih

end YM.OctoberReview
#print axioms YM.OctoberReview.push_signed_distance
#print axioms YM.OctoberReview.history_signed_distance
