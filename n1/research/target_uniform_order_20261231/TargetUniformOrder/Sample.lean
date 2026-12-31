import TargetUniformOrder.Read
import TargetUniformOrder.Controls
import TargetUniformOrder.Orders

/-! Finite continuity follows directly from the target sum. This cost may depend on both regulators. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

theorem sample_order : FiniteOrder (latticeForm c N a β Z l) := by
  intro m n
  let x : (Fin k → Lattice (N m n)) → Sites k := site (N m n) (a m n)
  let w := amplitude (N m n) (a m n) (β m n) c (Z m n) l
  refine ⟨{(0,0)},∑ i, ‖w i‖,Finset.sum_nonneg fun _ _ => norm_nonneg _,fun f => ?_⟩
  have he : latticeForm c N a β Z l m n f = ∑ i, w i * f (x i) := by
    change latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f = _
    unfold latticeCorrelation w x amplitude site
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℂ f (x i)).trans
    (lower (Finset.mem_singleton_self _) f)) (norm_nonneg _)

end
end TargetReconstruction.UniformOrder
