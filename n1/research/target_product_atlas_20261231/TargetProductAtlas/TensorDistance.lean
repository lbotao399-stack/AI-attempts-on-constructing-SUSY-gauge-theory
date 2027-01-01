import TargetCellBounds.SelectRows

/-! Control changes of a tensor in the joint test topology by changes of its factors. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {D : Box k}

theorem gauge_sum {I : Type} (T : Finset I) (s : Orders) (f : I → TestSpace (Sites k)) :
    gauge s (∑ i ∈ T, f i) ≤ ∑ i ∈ T, gauge s (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)

theorem gauge_change (s : Orders) :
    ∃ (C : ℝ) (t : Fin k → Orders), ∀ u v : Inputs D,
      gauge s (Boundary.tensor (vals v) - Boundary.tensor (vals u)) ≤ changeBound C t u v := by
  obtain ⟨C,t,_,ht⟩ := tensor_gauge k s
  refine ⟨C,fun _ => t,fun u v => ?_⟩
  rw [expansion]
  refine (gauge_sum _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul_eq_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact ht _

end
end TargetReconstruction.UniformOrder
