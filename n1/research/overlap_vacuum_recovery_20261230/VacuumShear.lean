import GoT.Defs

/-!
# The two elementary shear subgroups of the spin cover
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

def upper (z : ℂ) : SL2 := ⟨!![1,z;0,1], by simp [Matrix.det_fin_two]⟩
def lower (z : ℂ) : SL2 := ⟨!![1,0;z,1], by simp [Matrix.det_fin_two]⟩
def diag : SL2 := ⟨!![(2:ℂ),0;0,1/2], by norm_num [Matrix.det_fin_two]⟩

theorem upper_add (z w : ℂ) : upper (z+w) = upper z * upper w := by
  apply Subtype.ext
  change !![(1:ℂ),z+w;0,1] = !![1,z;0,1] * !![1,w;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem lower_add (z w : ℂ) : lower (z+w) = lower z * lower w := by
  apply Subtype.ext
  change !![(1:ℂ),0;z+w,1] = !![1,0;z,1] * !![1,0;w,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upper_scale (z : ℂ) : diag * upper z = upper (4*z) * diag := by
  apply Subtype.ext
  change !![(2:ℂ),0;0,1/2] * !![1,z;0,1] = !![1,4*z;0,1] * !![2,0;0,1/2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem lower_scale (z : ℂ) : lower z * diag = diag * lower (4*z) := by
  apply Subtype.ext
  change !![(1:ℂ),0;z,1] * !![2,0;0,1/2] = !![2,0;0,1/2] * !![1,0;4*z,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

#print axioms VacuumBalance.upper
#print axioms VacuumBalance.lower
#print axioms VacuumBalance.diag
#print axioms VacuumBalance.upper_add
#print axioms VacuumBalance.lower_add
#print axioms VacuumBalance.upper_scale
#print axioms VacuumBalance.lower_scale
end VacuumBalance
