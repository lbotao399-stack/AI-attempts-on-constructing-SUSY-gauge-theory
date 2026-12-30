import XuGap.WardGramPressure

/-!
# Elementary product estimates for a simultaneous change of scale
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardGram

theorem power_loss {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) (n : ℕ) :
    1 - r^n ≤ (n:ℝ) * (1-r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ h h' (n := n)) (sub_nonneg.mpr h')
    nlinarith

theorem product_loss {I : Type*} (s : Finset I) (f : I → ℝ)
    (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hp := Finset.prod_le_one (s := s) (fun i _ => h i) (fun i _ => h' i)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h' i)) (sub_nonneg.mpr hp)]

#print axioms XuGap.WardGram.power_loss
#print axioms XuGap.WardGram.product_loss

end XuGap.WardGram
