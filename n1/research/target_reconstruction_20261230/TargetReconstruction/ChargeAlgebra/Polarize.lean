import TargetReconstruction.ChargeAlgebra.Nodes

namespace TargetReconstruction
open Matrix Complex
open scoped ComplexConjugate

/-- Four upper triangular changes of basis recover the four matrix entries from their traces. -/
theorem polarize : Polarize := by
  intro F h
  have shear (z : ℂ) :
      F 0 0 + conj z * F 0 1 + (z * F 1 0 + z * conj z * F 1 1) + F 1 1 = 0 := by
    let M : SL2 := ⟨!![1, z; 0, 1], by simp [det_fin_two]⟩
    have hz := h M⁻¹
    rw [inv_inv] at hz
    simpa [M, Fin.sum_univ_two] using hz
  have h0 := shear 0
  have h1 := shear 1
  have hn := shear (-1)
  have hi := shear I
  simp only [map_zero, map_one, map_neg, conj_I, mul_neg, I_mul_I, neg_neg,
    zero_mul, one_mul, add_zero] at h0 h1 hn hi
  have h11 : F 1 1 = 0 := by linear_combination (h1 + hn) / 2 - h0
  have h00 : F 0 0 = 0 := by linear_combination h0 - h11
  have h01 : F 0 1 = 0 := by
    apply (mul_eq_zero.mp (show I * F 0 1 = 0 from by
      linear_combination I / 2 * (h1 - h0 - h11) - (hi - h0 - h11) / 2)).resolve_left I_ne_zero
  have h10 : F 1 0 = 0 := by linear_combination h1 - h0 - h11 - h01
  intro a b
  fin_cases a <;> fin_cases b <;> assumption

end TargetReconstruction
