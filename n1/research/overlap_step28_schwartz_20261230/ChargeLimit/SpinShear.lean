import ChargeLimit.Pauli
import ChargeLimit.SpinContinuity

/-! Elementary generators of the spin group. Upper shears can be
conjugated to arbitrarily small upper shears. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Vacua
open Physical Frames.Pauli

def lower (z : ℂ) : Spin := ⟨!![1,0;z,1],by simp [det_fin_two]⟩
def boost (t : ℂ) (h : t ≠ 0) : Spin := ⟨!![t,0;0,t⁻¹],by simp [det_fin_two,h]⟩

lemma shear_cont : Continuous shear := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

lemma shear_zero : shear 0 = (1:Spin) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma contract_shear (t : ℂ) (ht : t ≠ 0) (z : ℂ) :
    boost t ht * shear z = shear (t^2*z) * boost t ht := by
  apply Subtype.ext
  change (boost t ht).val * (shear z).val = (shear _).val * (boost t ht).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost,shear,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp

lemma lower_swap (z : ℂ) :
    Frames.Pauli.swap * lower z = shear (-z) * Frames.Pauli.swap := by
  apply Subtype.ext
  change Frames.Pauli.swap.val * (lower z).val = (shear _).val * Frames.Pauli.swap.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frames.Pauli.swap,lower,shear,Matrix.mul_apply,Fin.sum_univ_two]

lemma three_shears (A : Spin) (h : A.val 1 0 ≠ 0) :
    A = shear ((A.val 0 0-1)/A.val 1 0) * lower (A.val 1 0) *
      shear ((A.val 1 1-1)/A.val 1 0) := by
  have hd := A.property
  rw [det_fin_two] at hd
  apply Subtype.ext
  change A.val = (shear _).val * (lower _).val * (shear _).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear,lower,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> first | ring1 | linear_combination -hd

lemma lower_nonzero (A : Spin) (h : A.val 1 0 = 0) :
    (lower 1 * A).val 1 0 ≠ 0 := by
  have hd := A.property
  rw [det_fin_two,h,mul_zero,sub_zero] at hd
  change ((lower 1).val * A.val) 1 0 ≠ 0
  simp [lower,Matrix.mul_apply,Fin.sum_univ_two,h]
  exact left_ne_zero_of_mul_eq_one hd

end ChargeLimit.Vacua
