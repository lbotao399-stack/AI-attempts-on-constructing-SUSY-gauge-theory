import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset
variable {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Allow any external bounded weight of the labels
    and any reading with unit operator bound on each assignment. -/
theorem reweight (I : Finset ι) (u v : ι → E) (w : ι → ℝ)
    (hw : ∀ i ∈ I, ‖w i‖ ≤ 1)
    (T : ι → E →+ E) (hT : ∀ i ∈ I, ∀ x, ‖T i x‖ ≤ ‖x‖) :
    ‖(∑ i ∈ I, w i • T i (u i)) - ∑ i ∈ I, w i • T i (v i)‖ ≤
      ∑ i ∈ I, ‖u i - v i‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [← smul_sub, ← map_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)).trans (hT i hi _)

omit [NormedSpace ℝ E] in
/-- Summing a fiber can only decrease the comparison price. -/
theorem group_rows (I : Finset ι) (J : Finset κ) (u v : ι → κ → E) :
    (∑ i ∈ I, ‖(∑ j ∈ J, u i j) - ∑ j ∈ J, v i j‖) ≤
      ∑ i ∈ I, ∑ j ∈ J, ‖u i j - v i j‖ := by
  refine sum_le_sum ?_
  intro i _
  rw [← sum_sub_distrib]
  exact norm_sum_le _ _

theorem weighted_sum (I : Finset ι) (d : ι → ℝ) (p : ι → ℝ) (r : ℝ)
    (hd : ∀ i ∈ I, d i ≤ p i * r) :
    ∑ i ∈ I, d i ≤ (∑ i ∈ I, p i) * r := by
  rw [sum_mul]
  exact sum_le_sum hd

/-- Signed cancellation in the leading marginal need not survive the
    comparison norm. The physical limit uses the summed marginal. -/
theorem after_comparison (I : Finset ι) (u : ι → E) (m : ι → ℝ)
    (cut limit : E) :
    ‖(∑ i ∈ I, u i) - (∑ i ∈ I, m i) • limit‖ ≤
      (∑ i ∈ I, ‖u i - m i • cut‖) +
      ‖∑ i ∈ I, m i‖ * ‖cut - limit‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ i ∈ I, m i) • cut) _).trans ?_
  rw [← smul_sub, norm_smul, sum_smul, ← sum_sub_distrib]
  exact add_le_add (norm_sum_le _ _) le_rfl

omit [NormedSpace ℝ E] in
theorem compatibility (a b c : E) {x y : ℝ}
    (ha : ‖a - c‖ ≤ x) (hb : ‖b - c‖ ≤ y) :
    ‖a - b‖ ≤ x+y := by
  rw [norm_sub_rev] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans (add_le_add ha hb)

#print axioms Overlap.CoincidentSource.reweight
#print axioms Overlap.CoincidentSource.group_rows
#print axioms Overlap.CoincidentSource.weighted_sum
#print axioms Overlap.CoincidentSource.after_comparison
#print axioms Overlap.CoincidentSource.compatibility

end Overlap.CoincidentSource
