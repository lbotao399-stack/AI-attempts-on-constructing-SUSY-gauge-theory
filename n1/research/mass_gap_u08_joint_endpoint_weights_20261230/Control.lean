import Endpoint.Column

/-! The uncut measured block differs from the comparison block only inside a bounded radial factor. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset ExteriorRead
variable {α β : Type} [Fintype α] [Fintype β] {t u : ℝ}

theorem perturb_energy (A B : Matrix α β ℂ) :
    energy (A+B) ≤ 2 * energy A + 2 * energy B := by
  simp only [energy,add_apply,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem right_energy (A : Matrix α β ℂ) (H : Matrix β β ℂ)
    (h : ∀ v : β → ℂ, ∑ i, ‖(v ᵥ* H) i‖^2 ≤ u^2 * ∑ i, ‖v i‖^2) :
    energy (A * H) ≤ u^2 * energy A := by
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact h (A i)

theorem direct_column (B T : Matrix α β ℂ) (K J H : Matrix β β ℂ)
    (h : ∀ v : β → ℂ, ∑ i, ‖(v ᵥ* H) i‖^2 ≤ 1^2 * ∑ i, ‖v i‖^2)
    (hk : ∀ v : β → ℂ, ∑ i, ‖(v ᵥ* (K*J*H)) i‖^2 ≤ u^2 * ∑ i, ‖v i‖^2) :
    energy (B*K*J*H) ≤ 2 * (u^2 * energy T) + 2 * energy ((B-T)*K*J) := by
  have a : B*K*J*H = T*(K*J*H) + ((B-T)*K*J)*H := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc,add_sub_cancel]
  rw [a]
  refine (perturb_energy _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (right_energy _ _ hk) (by norm_num)) ?_)
  have e := right_energy ((B-T)*K*J) H h
  rw [one_pow,one_mul] at e
  exact mul_le_mul_of_nonneg_left e (by norm_num)

#print axioms Endpoint.perturb_energy
#print axioms Endpoint.right_energy
#print axioms Endpoint.direct_column

end Endpoint
end
