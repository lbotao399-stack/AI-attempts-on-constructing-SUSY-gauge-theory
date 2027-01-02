import KernelJets.Budget
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Cramer's identity with a substituted unit row. This allows off-diagonal cofactors with a zero central value. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open scoped Matrix

theorem cramer (R : Matrix ι ι ℝ) (good : IsUnit R.det) (i j : ι) :
    (R.updateRow j ((1 : Matrix ι ι ℝ) i)).det = R⁻¹ i j * R.det := by
  have e : ∑ k, R⁻¹ i k • R k = (1 : Matrix ι ι ℝ) i := by
    rw [← vecMul_eq_sum]
    exact congrArg (fun M : Matrix ι ι ℝ => M i) (nonsing_inv_mul R good)
  rw [← e,det_updateRow_sum,smul_eq_mul]

theorem identity_row (i : ι) : (∑ j, ‖(1 : Matrix ι ι ℝ) i j‖) = 1 := by
  simp [Matrix.one_apply,apply_ite abs]

theorem replaced (R : E → Matrix ι ι ℝ) (hd : 0 ≤ D)
    (rows : ∀ i, priced K u D 1 (fun z => WithLp.toLp 1 (R z i))) (i j : ι) :
    priced K u (Fintype.card ι*D) 1
      (fun z => ((R z).updateRow j ((1 : Matrix ι ι ℝ) i)).det) := by
  apply at_identity hd (fun z => (R z).updateRow j ((1 : Matrix ι ι ℝ) i))
  intro l
  by_cases h : l = j
  · subst l
    simp only [Matrix.updateRow_self]
    exact relax (constant K u _) le_rfl hd (norm_nonneg _)
      (by rw [one_norm]; exact (identity_row i).le)
  simp only [Matrix.updateRow_ne h]
  exact rows l

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.cramer
#print axioms XuGap.KernelJets.identity_row
#print axioms XuGap.KernelJets.replaced
