import XuGap.Sprint171Truncation

/-! Along actual power-of-three cell counts the hypotheses have no
positive lower density consequence. This example tests the logical
scope of the coefficient and limit assumptions only. -/
noncomputable section
open Finset Filter Topology MeasureTheory XuGap.Sprint110
namespace XuGap.Sprint171.Test

def half (i : ℕ) := 9^i

theorem room (i : ℕ) : (2*i+1)*(i+1) ≤ half i := by
  induction i with
  | zero => decide
  | succ i ih =>
    unfold half at *
    rw [pow_succ]
    nlinarith

theorem half_grows : Tendsto half atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro i
  exact le_trans (by change i ≤ (2*i+1)*(i+1); nlinarith) (room i)

theorem exact_budget {n : ℕ} (hn : n ≤ 5) (ξ : ℂ) (i j : ℕ) :
    budget (truncated n ξ) half (i,j) = (2*(i : ℝ)+1)^(3*n) * ‖connected ξ n‖ := by
  have hi : i < half i := lt_of_lt_of_le (by nlinarith) (room i)
  unfold budget
  rw [← sum_subset (fits n hi) (fun x _ hx => by
    rw [truncated_jet ξ hn, factors_outside hx, zero_mul, norm_zero])]
  calc
    _ = ∑ _x ∈ box n i, ‖connected ξ n‖ := by
      apply sum_congr rfl
      intro x hx
      rw [truncated_jet ξ hn, factors_inside hx, one_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul, box_card]; push_cast; rfl

theorem sparse {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (2*i+1)^(3*n) * (i+1) ≤ (roster n (half i)).card := by
  rw [roster_card]
  calc
    _ ≤ (2*i+1)^(3*n) * (i+1)^(3*n) := by
      exact Nat.mul_le_mul_left _ (le_self_pow₀ (by omega) (by omega))
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left ((room i).trans (by omega)) _

/-- Arbitrarily small fraction at all sufficiently large periods,
uniformly even over the cutoff index. -/
theorem no_density {n : ℕ} (hn : n = 3 ∨ n = 5) (ξ : ℂ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ j, budget (truncated n ξ) half (i,j) <
      c * ((roster n (half i)).card : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (‖connected ξ n‖ / c)
  filter_upwards [eventually_ge_atTop m] with i hi
  intro j
  rw [exact_budget (by omega)]
  have hh : ‖connected ξ n‖ < ((i : ℝ)+1)*c := by
    apply (div_lt_iff₀ hc).mp
    exact hm.trans (lt_of_le_of_lt (Nat.cast_le.mpr hi) (by linarith))
  have hs : (2*(i : ℝ)+1)^(3*n)*((i : ℝ)+1) ≤ ((roster n (half i)).card : ℝ) := by
    exact_mod_cast sparse (n := n) (by omega) i
  calc
    _ < (2*(i : ℝ)+1)^(3*n) * (((i : ℝ)+1)*c) := by gcongr
    _ = c * ((2*(i : ℝ)+1)^(3*n)*((i : ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hc.le

/-- Instantiation with the very same nonzero sector square. -/
theorem both_behaviors {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    {v : Λ → ℂ} {ξ : ℂ} (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (hz : ∫ t, v t ∂μ = 0)
    (hξ : ξ ≠ 0) {n : ℕ} (hn : n = 3 ∨ n = 5) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℕ, ∀ᶠ i in atTop, ∀ᶠ j in atTop, R < half i ∧
      B < ‖∑ x ∈ box n R, terminalAt (truncated n ξ) (i,j) x‖ ∧
      B < budget (truncated n ξ) half (i,j) ∧
      budget (truncated n ξ) half (i,j) < c * ((roster n (half i)).card : ℝ) := by
  obtain ⟨R, hR⟩ := escapes (selected hsq hz n) (no_charges n ξ half_grows) hn hsq hξ B
  refine ⟨R, ?_⟩
  filter_upwards [hR, no_density hn ξ hc] with i hi hi'
  filter_upwards [hi] with j hj
  exact ⟨hj.1, hj.2.1, hj.2.2, hi' j⟩

end XuGap.Sprint171.Test

#print axioms XuGap.Sprint171.Test.room
#print axioms XuGap.Sprint171.Test.half_grows
#print axioms XuGap.Sprint171.Test.exact_budget
#print axioms XuGap.Sprint171.Test.sparse
#print axioms XuGap.Sprint171.Test.no_density
#print axioms XuGap.Sprint171.Test.both_behaviors
