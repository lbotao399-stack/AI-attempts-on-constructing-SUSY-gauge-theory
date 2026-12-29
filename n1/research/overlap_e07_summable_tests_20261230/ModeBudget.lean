import MultiplierTests

/-!
# Scalar budgets for independent suprema
-/
noncomputable section
open Finset
namespace E07.Review

variable {p : ℕ} {A X : Type*} [NormedAddCommGroup X]

theorem mode_budget (s : Finset A) (cost : A → (Fin p → ℤ) → ℝ)
    (ψ : (Fin p → ℤ) → X) (h : ℕ) {C K b : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hn : ∀ i v, 0 ≤ cost i v)
    (common : ∀ v, ∑ i ∈ s, cost i v ≤ b * ‖ψ v‖)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    (∀ i ∈ s, Summable (fun v => envelope h C v * cost i v)) ∧
    ∑ i ∈ s, ∑' v, envelope h C v * cost i v ≤ b * (C * K * (2 * 4^p)) := by
  let a (i : A) (v : Fin p → ℤ) := envelope h C v * cost i v
  have pos (v : Fin p → ℤ) : 0 ≤ envelope h C v := by unfold envelope; positivity
  have ha (i v) : 0 ≤ a i v := mul_nonneg (pos v) (hn i v)
  have st := summable_tests h hC ψ growth
  have row (i : A) (hi : i ∈ s) : Summable (a i) := by
    apply Summable.of_nonneg_of_le (ha i) _ (st.mul_left b)
    intro v
    rw [mul_left_comm b]
    exact mul_le_mul_of_nonneg_left
      ((single_le_sum (fun k _ => hn k v) hi).trans (common v)) (pos v)
  refine ⟨row,?_⟩
  calc
    _ = ∑' v, ∑ i ∈ s, a i v := (Summable.tsum_finsetSum row).symm
    _ ≤ ∑' v, b * (envelope h C v * ‖ψ v‖) := by
      refine (summable_sum row).tsum_le_tsum (fun v => ?_) (st.mul_left b)
      unfold a
      rw [← mul_sum, mul_left_comm b]
      exact mul_le_mul_of_nonneg_left (common v) (pos v)
    _ ≤ _ := by
      rw [st.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tests_total h hC hK ψ growth) hb

#print axioms E07.Review.mode_budget
end E07.Review
