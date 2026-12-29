import VacuumShear

/-!
# Matrix factorization off the vanishing lower-left entry
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

theorem split (A : SL2) (h : A.1 1 0 ≠ 0) :
    A = upper ((A.1 0 0 - 1) / A.1 1 0) * lower (A.1 1 0) *
        upper ((A.1 1 1 - 1) / A.1 1 0) := by
  have e := A.2
  rw [Matrix.det_fin_two] at e
  apply Subtype.ext
  change A.1 = !![1,(A.1 0 0 - 1)/A.1 1 0;0,1] * !![1,0;A.1 1 0,1] *
    !![1,(A.1 1 1 - 1)/A.1 1 0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals first | ring1 | (linear_combination -e)

theorem move_chart (A : SL2) (h : A.1 1 0 = 0) : (lower 1 * A).1 1 0 ≠ 0 := by
  have e := A.2
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at e
  change (!![(1:ℂ),0;1,1] * A.1) 1 0 ≠ 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  exact left_ne_zero_of_mul_eq_one e

#print axioms VacuumBalance.split
#print axioms VacuumBalance.move_chart
end VacuumBalance
