import XuGap.WardGramEnergy

/-!
# Energy along either index
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

theorem column_le (A : Matrix J J ℂ) (v : J → ℂ) :
    ∑ j, ‖(A *ᵥ v) j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv J ℂ).symm v)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2] at hh
  exact hh

theorem energy_left (A : Matrix J J ℂ) (F : Matrix J I ℂ) :
    energy (A * F) ≤ ‖A‖ ^ 2 * energy F := by
  rw [energy_eq,energy_eq,Finset.sum_comm,Finset.sum_comm (γ := J)
    (f := fun j i => ‖F j i‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => column_le A (fun j => F j i)

theorem energy_right (F : Matrix I J ℂ) (A : Matrix J J ℂ) :
    energy (F * A) ≤ ‖A‖ ^ 2 * energy F := by
  rw [← energy_adjoint (F * A), Matrix.conjTranspose_mul, ← energy_adjoint F,
    ← Matrix.l2_opNorm_conjTranspose A]
  exact energy_left _ _

theorem energy_contract (A : Matrix J J ℂ) (F : Matrix J I ℂ) (ha : ‖A‖ ≤ 1) :
    energy (A * F) ≤ energy F := by
  apply (energy_left A F).trans
  have h : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
  exact mul_le_of_le_one_left (by rw [energy_eq]; positivity) h

#print axioms XuGap.WardGram.column_le
#print axioms XuGap.WardGram.energy_left
#print axioms XuGap.WardGram.energy_right
#print axioms XuGap.WardGram.energy_contract

end XuGap.WardGram
