import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! Gauge-dependent cells and masks, with finite signed assembly before
the variation sum. No measurable enumeration of all partitions is needed. -/

variable {α β γ : Type*}

theorem coarsen [DecidableEq β] (s : Finset α) (t : Finset β)
    (cell : α → β) (x y : α → ℂ)
    (h : ∀ i ∈ s, cell i ∈ t) :
    ∑ b ∈ t, ‖(∑ i ∈ s with cell i = b, x i)
                   - (∑ i ∈ s with cell i = b, y i)‖
        ≤ ∑ i ∈ s, ‖x i - y i‖ := by
  calc
    _ ≤ ∑ b ∈ t, ∑ i ∈ s with cell i = b, ‖x i - y i‖ := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    _ = _ := Finset.sum_fiberwise_of_maps_to h _

theorem joint_mask (s : Finset α) (x y u : α → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    ‖(∑ i ∈ s, u i * x i) - (∑ i ∈ s, u i * y i)‖ ≤
      ∑ i ∈ s, ‖x i - y i‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu i hi)

theorem before_gauge [DecidableEq β] (d : Finset γ) (p : γ → ℝ)
    (s : γ → Finset α) (t : γ → Finset β) (cell : γ → α → β) (x y : γ → α → ℂ)
    (hp : ∀ b ∈ d, 0 ≤ p b) (h : ∀ b ∈ d, ∀ i ∈ s b, cell b i ∈ t b) :
    (∑ b ∈ d, p b * ∑ j ∈ t b, ‖(∑ i ∈ s b with cell b i = j, x b i)
                   - (∑ i ∈ s b with cell b i = j, y b i)‖)
        ≤ ∑ b ∈ d, p b * ∑ i ∈ s b, ‖x b i - y b i‖ := by
  exact Finset.sum_le_sum fun b hb ↦
    mul_le_mul_of_nonneg_left (coarsen _ _ _ _ _ (h b hb)) (hp b hb)

theorem signed_assembly (s : Finset α) (t : Finset β) (x y : β → α → ℂ)
    (σ : β → ℂ) (E : β → ℝ) (h : ∀ j ∈ t, ∑ i ∈ s, ‖x j i - y j i‖ ≤ E j) :
    ∑ i ∈ s, ‖(∑ j ∈ t, σ j * x j i) - (∑ j ∈ t, σ j * y j i)‖
          ≤ ∑ j ∈ t, ‖σ j‖ * E j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, ‖σ j‖ * ‖x j i - y j i‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, ← norm_mul]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _)

#print axioms Overlap.SeaMass.coarsen
#print axioms Overlap.SeaMass.joint_mask
#print axioms Overlap.SeaMass.before_gauge
#print axioms Overlap.SeaMass.signed_assembly

end Overlap.SeaMass
