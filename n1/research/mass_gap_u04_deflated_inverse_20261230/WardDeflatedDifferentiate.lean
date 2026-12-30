import XuGap.WardDeflatedRecover

/-!
# Count the chosen slot in each monomial with no analytic differentiation
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

theorem counted_series {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, energy (column A i) * (t * series (levels (remove A (column A i))) t) =
      ∑ u : Finset I, t^u.card * (item (levels A) u * (u.card:ℝ)) := by
  let x := levels A
  have h : ∀ i, 0 ≤ (t • x) i := fun i => mul_nonneg ht (levels_nonneg A i)
  calc
    _ = t * ∑ i, energy (column A i) * series (levels (remove A (column A i))) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = (∑ u : Finset I, item (t • x) u) *
        ∑ i, (t • x) i * (1+(t • x) i)⁻¹ := by
      rw [response _ ht,series_all,mul_left_comm t]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [slots_sum _ h]
      apply Finset.sum_congr rfl
      intro u _
      rw [scaled_item,mul_assoc]

#print axioms XuGap.WardDeflated.counted_series

end XuGap.WardDeflated
