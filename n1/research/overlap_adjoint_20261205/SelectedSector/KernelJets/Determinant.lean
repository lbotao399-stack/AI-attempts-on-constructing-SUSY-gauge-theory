import WickJets.Curry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A dimension-independent determinant norm for the row sum norm. The permutation terms form a subset of the functions selecting one entry per row. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem determinant_le (A : Matrix ι ι ℝ) :
    ‖A.det‖ ≤ ∏ i, ∑ j, ‖A i j‖ := by
  let e : Equiv.Perm ι ↪ (ι → ι) := ⟨fun s i => s i,fun _ _ h => Equiv.ext (congrFun h)⟩
  let f : (ι → ι) → ℝ := fun s => ∏ i, ‖A i (s i)‖
  rw [← det_transpose,Matrix.det_apply',Fintype.prod_sum (fun i j => ‖A i j‖)]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ s ∈ Finset.univ.map e, f s) ?_ ?_)
  · rw [Finset.sum_map]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [norm_mul,norm_prod]
    have h : ‖((↑(Equiv.Perm.sign s) : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    rw [h,one_mul]
    exact le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)

omit [DecidableEq ι] in
theorem one_norm (v : PiLp 1 (fun _ : ι => ℝ)) : ‖v‖ = ∑ i, ‖v i‖ := by
  rw [PiLp.norm_eq_sum (by simp)]
  simp

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.determinant_le
#print axioms XuGap.KernelJets.one_norm
