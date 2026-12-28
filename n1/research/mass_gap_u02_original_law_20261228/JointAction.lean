import XuGap.AuxiliarySlots

/-!
# Onsite generator on the sum of the two copies

Only one diagonal block contributes to the Jacobian. The off-diagonal
blocks cancel in the variation of the joint quadratic form.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

def jointAxial (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) : CBlock (r.slots ⊕ r.slots) :=
  fromBlocks (originalAxial r U) chir (chir * r.actualD U) 0

theorem jointAxial_trace (h : originalActive r U) :
    (jointAxial r U).trace = (originalIndex r U : ℂ) := by
  rw [← originalAxial_trace h]
  simp [jointAxial,trace,Fintype.sum_sum_type]

theorem jointAxial_cross (h : originalActive r U) :
    (chir * r.actualD U)ᵀ * (-charge) + actualU1Form r U * chir = 0 := by
  rw [transpose_mul,mul_neg,Matrix.mul_assoc,original_chir_charge,← Matrix.mul_assoc,
    original_dirac_charge h]
  exact neg_add_cancel _

theorem jointAxial_other (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) :
    chirᵀ * actualU1Form r U + (-charge) * (chir * r.actualD U) = 0 := by
  change chirᵀ * (charge * r.actualD U) + _ = _
  rw [← Matrix.mul_assoc,original_chir_charge,Matrix.mul_assoc,neg_mul,add_neg_cancel]

theorem jointAxial_symmetry (h : originalActive r U) :
    (jointAxial r U)ᵀ * jointForm (actualU1Form r U) (-charge) +
    jointForm (actualU1Form r U) (-charge) * jointAxial r U = 0 := by
  simp only [jointAxial,jointForm,fromBlocks_transpose,fromBlocks_multiply,
    zero_mul,mul_zero,zero_add,add_zero,transpose_zero,fromBlocks_add,originalAxial_symmetry h,
    jointAxial_cross h,jointAxial_other,fromBlocks_zero]

theorem jointAxial_rows (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B : Matrix (Fin k) r.slots ℂ) (j : Fin k) :
    (jointRows B B * jointAxial r U) j = jointRows (B * chir) (B * chir) j := by
  change jointRows B B j ᵥ* jointAxial r U = _
  have hl : jointRows B B j ∘ Sum.inl = B j := rfl
  have hr : jointRows B B j ∘ Sum.inr = B j := rfl
  rw [jointAxial,vecMul_fromBlocks,hl,hr,vecMul_zero,add_zero,← vecMul_add,originalAxial,
    ← mul_add,sub_add_cancel,mul_one]
  rfl

theorem jointAxial_variation (h : originalActive r U) (B : Matrix (Fin k) r.slots ℂ) :
    slotVariation (jointOrder (slotOrder r.geometry.n)) (jointForm (actualU1Form r U) (-charge))
      (jointRows B B) (jointAxial r U) = (originalIndex r U : ℂ) *
        jointWord (slotOrder r.geometry.n) (actualU1Form r U) (-charge) B B := by
  rw [← jointAxial_trace h,jointWord]
  have hn := slotCount_pos r.geometry.n
  exact slotVariation_preserved (jointOrder (slotOrder r.geometry.n)) (by omega) _
    (jointForm_skew (actualU1Form_skew r U h) (by rw [transpose_neg,original_charge_skew]))
    _ _ (jointAxial_symmetry h)

end XuGap

#print axioms XuGap.jointAxial_trace
#print axioms XuGap.jointAxial_cross
#print axioms XuGap.jointAxial_other
#print axioms XuGap.jointAxial_symmetry
#print axioms XuGap.jointAxial_rows
#print axioms XuGap.jointAxial_variation
