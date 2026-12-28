import XuGap.AuxiliaryUnit
import XuGap.AuxiliaryDecoupling
import XuGap.JointAction

/-!
# Exact onsite selection for the source with its auxiliary contacts

All statements here are coefficient identities, through maximal
saturation and at coincident rows. The auxiliary rows may be varied
separately to read the lower-degree contractions.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

def originalJoint (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B F : Matrix (Fin k) r.slots ℂ) : ℂ :=
  (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
    jointWord (slotOrder r.geometry.n) (actualU1Form r U) (-charge) B F

def originalCorrected (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) : ℂ := originalJoint r U B B

theorem originalJoint_decoupled (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) : originalJoint r U B 0 = originalProduct r U B := by
  by_cases h : originalActive r U
  · rw [originalJoint,jointWord_decoupled _ (slotCount_pos _) (originalSlots_halves _)
      _ _ (actualU1Form_skew r U h) (by rw [transpose_neg,original_charge_skew]),
      original_auxiliary_unit r,one_mul]
    rfl
  unfold originalActive at h
  simp [originalJoint,originalProduct,not_ne_iff.mp h]

theorem originalCorrected_empty (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin 0) r.slots ℂ) : originalCorrected r U B = originalProduct r U B := by
  have he : B = 0 := by ext i; exact Fin.elim0 i
  rw [originalCorrected,he,originalJoint_decoupled]

theorem jointRows_update (B : Matrix (Fin k) r.slots ℂ) (j : Fin k) (u : r.slots → ℂ) :
    jointRows (B.updateRow j u) (B.updateRow j u) =
      (jointRows B B).updateRow j (Sum.elim u u) := by
  ext a i
  cases i <;> simp [jointRows,updateRow_apply]

theorem originalCorrected_onsite (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) :
    (∑ j, originalCorrected r U (B.updateRow j ((B * (chir (n := r.geometry.n))) j))) =
      (originalIndex r U : ℂ) * originalCorrected r U B := by
  by_cases h : originalActive r U
  · simp only [originalCorrected,originalJoint,← Finset.mul_sum]
    rw [mul_left_comm (originalIndex r U : ℂ),← jointAxial_variation h]
    apply congrArg (_ * ·)
    rw [slotVariation]
    apply Finset.sum_congr rfl
    intro j _
    rw [jointWord,jointAxial_rows,jointRows_update (r := r)]
    rfl
  unfold originalActive at h
  simp [originalCorrected,originalJoint,not_ne_iff.mp h]

theorem originalCorrected_eigen (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) (j : Fin k) (z : ℂ) :
    originalCorrected r U (B.updateRow j (z • B j)) = z * originalCorrected r U B := by
  have hn := slotCount_pos r.geometry.n
  have he : Sum.elim (z • B j) (z • B j) = z • jointRows B B j := by
    funext i
    cases i <;> rfl
  simp only [originalCorrected,originalJoint,jointWord,jointRows_update (r := r),he]
  rw [mul_left_comm z]
  exact congrArg (_ * ·) (inSlot_eigen (jointOrder (slotOrder r.geometry.n)) (by omega)
    _ _ _ _)

theorem originalCorrected_selection {B : Matrix (Fin k) r.slots ℂ}
    {z : Fin k → ℂ} (hz : chiralRows B z) (h : originalCorrected r U B ≠ 0) :
    (∑ j, z j) = (originalIndex r U : ℂ) := by
  have he := originalCorrected_onsite r U B
  have hb (j : Fin k) : (B * (chir (n := r.geometry.n))) j = z j • B j := hz j
  simp_rw [hb,originalCorrected_eigen] at he
  rw [← Finset.sum_mul] at he
  exact mul_right_cancel₀ h he

end XuGap

#print axioms XuGap.originalJoint_decoupled
#print axioms XuGap.originalCorrected_empty
#print axioms XuGap.jointRows_update
#print axioms XuGap.originalCorrected_onsite
#print axioms XuGap.originalCorrected_eigen
#print axioms XuGap.originalCorrected_selection
