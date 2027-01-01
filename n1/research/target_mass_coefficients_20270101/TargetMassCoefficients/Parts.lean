import TargetMassCoefficients.Entries

/-! Zeroth and first variations of the same undivided cofactor equation. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {f : Grass ι →ₗ[ℂ] ℂ} (vanish : ∀ i x, f (Paper.deriv i x) = 0)
variable (A H : Matrix ι ι ℂ)

include vanish in
theorem right (x : Grass ι) (i j : ι) :
    f (Paper.deriv i x * gen j) = (f x • (1 : Matrix ι ι ℂ)) i j := by
  have e := vanish i (x * gen j)
  rw [deriv_gen, map_sub, sub_eq_zero] at e
  rw [← e, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

include vanish in
theorem first_equation (ha : Aᵀ = -A) :
    A * slots f (gaussianOn A) = (-f (gaussianOn A)) • (1 : Matrix ι ι ℂ) := by
  ext i j
  have h := right vanish (gaussianOn A) i j
  rw [deriv_gaussian, row_sum A ha] at h
  rw [neg_smul, Matrix.neg_apply]
  exact neg_eq_iff_eq_neg.mp h

theorem response_deriv (i : ι) :
    Paper.deriv i (gaussianOn A * form H) =
      gaussianOn A * slopeForm H i + gaussianOn A * form H * slopeForm A i := by
  have cen := Subalgebra.mem_center_iff.mp (form_even H) (slopeForm A i)
  rw [passes_form, deriv_form, deriv_gaussian, mul_assoc, cen, ← mul_assoc]

include vanish in
theorem second_equation (ha : Aᵀ = -A) (hh : Hᵀ = -H) :
    A * slots f (gaussianOn A * form H) + H * slots f (gaussianOn A) =
      (-f (gaussianOn A * form H)) • (1 : Matrix ι ι ℂ) := by
  ext i j
  have h := right vanish (gaussianOn A * form H) i j
  rw [response_deriv, add_mul, map_add, row_sum H hh, row_sum A ha] at h
  rw [neg_smul, Matrix.neg_apply, Matrix.add_apply, ← h]
  abel

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.right
#print axioms TargetMassCoefficients.first_equation
#print axioms TargetMassCoefficients.response_deriv
#print axioms TargetMassCoefficients.second_equation
