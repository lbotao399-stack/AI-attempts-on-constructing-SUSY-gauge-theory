-- SPDX-License-Identifier: Apache-2.0
import SignedKernel

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {G : Gauge}

/-- A bounded outgoing gauge mark at any depth of the actual October history
    inherits the fine integrated error, including the normalization in each source. -/
theorem sea_history_mark_error (A : History G) (N p : ℕ)
    (F B : (m : ℕ) → Config G (A.S.side m p) → X)
    (hF : ∀ m, m ≤ N → Integrable (F m) (prior G (A.S.side m p)))
    (hB : ∀ m, m ≤ N → Integrable (B m) (prior G (A.S.side m p)))
    (sF : ∀ m, m < N → F m = (A.levels.clock.op m p).push (A.β N p (m+1)) (F (m+1)))
    (sB : ∀ m, m < N → B m = (A.levels.clock.op m p).push (A.β N p (m+1)) (B (m+1)))
    (m : ℕ) (hm : m ≤ N) (φ : Config G (A.S.side m p) → ℝ)
    (hφ : Measurable φ) (hb : ∀ V, ‖φ V‖ ≤ 1) :
    ‖∫ V, φ V • (F m V - B m V) ∂prior G (A.S.side m p)‖ ≤
    ∫ U, ‖F N U - B N U‖ ∂prior G (A.S.side N p) := by
  have hd := (hF m hm).sub (hB m hm)
  have marked := hd.bdd_smul 1 hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  calc
    _ ≤ ∫ V, ‖φ V • (F m V - B m V)‖ ∂prior G (A.S.side m p) := norm_integral_le_integral_norm _
    _ ≤ ∫ V, ‖F m V - B m V‖ ∂prior G (A.S.side m p) := by
      apply integral_mono marked.norm hd.norm
      intro V
      change ‖φ V • (F m V - B m V)‖ ≤ ‖F m V - B m V‖
      rw [norm_smul]
      simpa using mul_le_mul_of_nonneg_right (hb V) (norm_nonneg (F m V - B m V))
    _ ≤ _ := YM.OctoberReview.history_signed_distance A N p F B hF hB sF sB m hm

#print axioms sea_history_mark_error
end OctoberRecovery
