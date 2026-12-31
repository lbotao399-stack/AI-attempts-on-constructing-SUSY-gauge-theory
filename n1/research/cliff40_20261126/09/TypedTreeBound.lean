import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace TypedTreeBound

/-- The degree factorial is paid by the exponential cover reserve. -/
theorem degree_reserve (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  exact Real.pow_div_factorial_le_exp x hx k

/-- Two distinguished labels cost the ordered placement count, not the square
of an unmarked scalar bound. -/
theorem ordered_placement (m : ℕ) :
    ((m+2 : ℕ) : ℝ) * ((m+1 : ℕ) : ℝ) =
      2 * ((m+2).choose 2 : ℝ) := by
  have h : 2 * (m+2).choose 2 = (m+2)*(m+1) := by
    rw [Nat.mul_comm 2, Nat.choose_two_right, Nat.div_mul_cancel (m+2).even_mul_pred_self.two_dvd]
    simp
  exact_mod_cast h.symm

theorem mixed_geometric (q K A S : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' m : ℕ, (((m+2 : ℕ) : ℝ) * ((m+1 : ℕ) : ℝ)) *
      q ^ m * (K * A * S)) =
        2 * K * A * S / (1-q)^3 := by
  simp_rw [ordered_placement]
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have h := tsum_choose_mul_geometric_of_norm_lt_one 2 hnorm
  calc
    _ = ∑' m : ℕ, ((m+2).choose 2 : ℝ) * q ^ m * (2*K*A*S) := by
      congr 1
      ext m
      ring
    _ = _ := by rw [tsum_mul_right, h]; ring

/-- Ordered r distinct marks share one tree, so the factorial is explicit. -/
theorem all_typed_geometric (q P : ℝ) (r : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' m : ℕ, ((m+r).descFactorial r : ℝ) * q ^ m * P) =
        (r.factorial : ℝ) * P / (1-q)^(r+1) := by
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have h := tsum_choose_mul_geometric_of_norm_lt_one r hnorm
  calc
    _ = ∑' m : ℕ, ((m+r).choose r : ℝ) * q ^ m * ((r.factorial : ℝ)*P) := by
      congr 1
      ext m
      ring
    _ = _ := by rw [tsum_mul_right, h]; ring

/-- One added warning is charged with the same union event even if it
coincides with an existing warning. -/
theorem warning_union_card {ι : Type*} [DecidableEq ι] (old : Finset ι) (w : ι) :
    old.card + 1 ≤ 2 * (insert w old).card := by
  by_cases h : w ∈ old
  · rw [Finset.insert_eq_of_mem h]
    have hp : 0 < old.card := Finset.card_pos.mpr ⟨w,h⟩
    omega
  · rw [Finset.card_insert_of_notMem h]
    omega

/-- A single seed may pay both compulsory marks, without charging it twice. -/
theorem mandatory_seed_reserve (μ : ℝ) (hμ : 0 ≤ μ) (m shares : ℕ)
    (hm : m ≤ 2) (hs : 0 < m → 1 ≤ shares) :
    μ * (m : ℝ) / 2 ≤ μ * (shares : ℝ) := by
  by_cases hz : m = 0
  · simp [hz, mul_nonneg hμ (Nat.cast_nonneg shares)]
  · have hs' : (1 : ℝ) ≤ shares := by exact_mod_cast hs (Nat.pos_of_ne_zero hz)
    have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    nlinarith [mul_nonneg hμ (sub_nonneg.mpr hs'), mul_nonneg hμ (sub_nonneg.mpr hm')]

#print axioms warning_union_card
#print axioms mandatory_seed_reserve
#print axioms all_typed_geometric
#print axioms degree_reserve
#print axioms ordered_placement
#print axioms mixed_geometric

end TypedTreeBound
