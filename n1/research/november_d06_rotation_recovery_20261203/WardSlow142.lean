import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace D06.R142WardSlow

/-- The short kernel never needs more than one factor of the lag length. -/
theorem small_clock {s n : ℝ} (hs : 0 ≤ s) (hle : s ≤ n) :
    s^2 ≤ s*n := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hle)]

theorem clipped_linear (s : ℝ) (hs : 0 ≤ s) :
    min (s^2) 1 ≤ s := by
  by_cases h : s ≤ 1
  · exact le_trans (min_le_left _ _) (by nlinarith [mul_nonneg hs (sub_nonneg.mpr h)])
  · exact le_trans (min_le_right _ _) (le_of_not_ge h)

/-- Upper bound common to both folded thermal arcs. -/
theorem two_arcs {a b z c : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (hz : 0 ≤ z) : z*(a+b) ≤ 2*c*z := by
  nlinarith [mul_nonneg hz (sub_nonneg.mpr ha), mul_nonneg hz (sub_nonneg.mpr hb)]

/-- Mean-pair proof of block smearing: the symmetric pair of ratios dominates two. -/
theorem smear_pair (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2 ≤ x/y+y/x := by
  have h : 0 < x*y := mul_pos hx hy
  apply (le_of_mul_le_mul_right (a := x*y) (by
    field_simp [ne_of_gt hx,ne_of_gt hy]
    nlinarith [sq_nonneg (x-y)]) h)

/-- Exact thermal geometric-sum cap prior to passing to h=−log q. -/
theorem gap_power (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (l : ℕ) :
    1-q^l ≤ (l : ℝ)*(1-q) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, Nat.cast_succ]
    have hle := pow_le_one₀ h0 h1 (n := l)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h1)]

theorem exact_short_kernel (q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (l n : ℕ)
    (hn : l ≤ n) :
    (1-q^l)^2 ≤ (l : ℝ)*(1-q)*(1-q^n) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have hmon : q^n ≤ q^l := by
    rw [hk,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq h1)
  rw [pow_two]
  apply mul_le_mul (gap_power q hq h1 l) (by linarith : 1-q^l ≤ 1-q^n)
      (sub_nonneg.mpr (pow_le_one₀ hq h1)) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1))

/-- Coefficient of onsite true scalar mass in the complete fermionic stress. -/
theorem site_split (m b k : ℝ) :
    -(m-b)/4 + k + (m/2)/2 = b/4+k := by ring

theorem mixed_square (b m : ℝ) :
    (b+m/2)^2-b^2=b*m+m^2/4 := by ring

/-- Substituting L²=B₀/W³ gives exactly the target scale, with no cube normalization lost. -/
theorem short_budget (W b : ℝ) (hW : W ≠ 0) :
    W^5*(b/W^3) = W^2*b := by field_simp

/-- A normalized block difference contains two blocks, not k overlapping copies. -/
theorem block_energy (n : ℝ) (hp : n ≠ 0) :
    n*(1/n)^2 + n*(-1/n)^2 = 2/n := by field_simp; ring

#print axioms small_clock
#print axioms clipped_linear
#print axioms two_arcs
#print axioms smear_pair
#print axioms gap_power
#print axioms exact_short_kernel
#print axioms site_split
#print axioms mixed_square
#print axioms short_budget
#print axioms block_energy
end D06.R142WardSlow
