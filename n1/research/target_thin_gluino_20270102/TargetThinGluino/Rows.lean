import TargetThinGluino.Doubled

/-! Complex rows may depend on the gauge field. The row identities are at one fixed field. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def row {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A : Matrix n n ℂ) (f : n → E) (i : n) : E := ∑ j, A i j • f j

omit [DecidableEq n] in
theorem row_mul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A B : Matrix n n ℂ) (f : n → E) (i : n) :
    row (A * B) f i = row A (row B f) i := by
  simp only [row, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem row_one {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : n → E) (i : n) : row 1 f i = f i := by
  simp [row, Matrix.one_apply]

omit [DecidableEq n] in
theorem row_neg {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Matrix n n ℂ) (f : n → E) (i : n) :
    row (-A) f i = -row A f i := by
  simp [row, Finset.sum_neg_distrib]

omit [DecidableEq n] in
theorem row_map {E H : Type*} [AddCommMonoid E] [Module ℂ E]
    [AddCommMonoid H] [Module ℂ H] (A : Matrix n n ℂ) (f : n → E) (i : n)
    (L : E →ₗ[ℂ] H) :
    L (row A f i) = row A (fun j => L (f j)) i := by
  simp [row, map_sum]

end
end TargetThinGluino

#print axioms TargetThinGluino.row
#print axioms TargetThinGluino.row_mul
#print axioms TargetThinGluino.row_one
#print axioms TargetThinGluino.row_neg
#print axioms TargetThinGluino.row_map
