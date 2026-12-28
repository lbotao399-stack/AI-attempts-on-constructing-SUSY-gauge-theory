import XuGap.ActualU2ChargeOrientation
namespace XuGap.ActualU2LocalContact
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2GWAlgebra ActualU2ChargeOrientation ActualU2VacuumSign
variable {n:ℕ} [NeZero n]
theorem charge_square : (charge:Op n)*charge= -1 := by
  rw [charge_eq]
  simp only [neg_mul,mul_neg,neg_neg]
  rw [mul_assoc J chir,←mul_assoc chir J,chir_J_commute,mul_assoc J chir,actual_chir_sq,mul_one,J_square]
theorem actual_contact_inverse : (charge:Op n)⁻¹= -charge := by
  apply Matrix.inv_eq_left_inv
  rw [neg_mul,charge_square,neg_neg]
theorem actual_contact_skew : ((charge:Op n)⁻¹)ᵀ= -(charge:Op n)⁻¹ := by
  rw [actual_contact_inverse,Matrix.transpose_neg,charge_transpose]
theorem actual_contact_site_color (i j:Slot n) (h:i.1≠j.1 ∨ i.2.2≠j.2.2) :
    ((charge:Op n)⁻¹) i j=0 := by
  rw [actual_contact_inverse,Matrix.neg_apply]
  unfold charge liftSpin
  rcases h with h|h <;> simp [h]
theorem actual_contact_opposite_chiral (i j:Slot n)
    (h:(i.2.1.val<2)≠(j.2.1.val<2)) : ((charge:Op n)⁻¹) i j=0 := by
  rcases i with ⟨x,si,ci⟩
  rcases j with ⟨y,sj,cj⟩
  rw [actual_contact_inverse,Matrix.neg_apply]
  unfold charge liftSpin
  rw [chargeSpin_literal]
  split
  · fin_cases si <;> fin_cases sj <;> simp_all
  · simp
#print axioms charge_square
#print axioms actual_contact_inverse
#print axioms actual_contact_skew
#print axioms actual_contact_site_color
#print axioms actual_contact_opposite_chiral
end
end XuGap.ActualU2LocalContact
