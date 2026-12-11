import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace D06Packed138
open scoped BigOperators

/-- If a selected variable is read in the interaction support, its scalar
contraction may be lost, but untouched variables remain contracted. -/
theorem support_budget (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (J r k : ℕ) (hrk : r ≤ k) (hkJ : k ≤ J) :
    s^(J-r) ≤ s^(J-k) := by
  exact pow_le_pow_of_le_one hs hs1 (by omega)

/-- A tuple of walks loses at most the sum of their lengths. -/
theorem union_le_lengths {α : Type*} [DecidableEq α] {ι : Type*}
    (I : Finset ι) (S : ι → Finset α) (k : ι → ℕ)
    (h : ∀ i ∈ I, (S i).card ≤ k i) :
    (I.biUnion S).card ≤ ∑ i ∈ I, k i := by
  exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum h)

/-- Factoring out all J single-link contractions; multiplicities in the walk
tuple only increase the inverse-s power and hence give an upper bound. -/
theorem inverse_support_budget (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (J r k : ℕ) (hrJ : r ≤ J) (hrk : r ≤ k) :
    s^(J-r) ≤ s^J * (s⁻¹)^k := by
  have hi : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  have hp : (s⁻¹)^r ≤ (s⁻¹)^k := pow_le_pow_right₀ hi hrk
  have he : s^(J-r) * s^r = s^J := by
    rw [← pow_add, Nat.sub_add_cancel hrJ]
  have hn : s^r ≠ 0 := pow_ne_zero _ (ne_of_gt hs)
  calc
    s^(J-r) = s^J * (s⁻¹)^r := by
      rw [← he, inv_pow]
      field_simp
    _ ≤ s^J * (s⁻¹)^k := mul_le_mul_of_nonneg_left hp (pow_nonneg hs.le _)

/-- The interaction penalty is quadratic in the offdiagonal row
majorant. This numeric lemma records the chosen half-contraction margin. -/
theorem half_contraction (J c d E : ℝ) (hJ : 0 ≤ J)
    (h : E ≤ c*d/2) :
    Real.exp (J*(-c*d+E)) ≤ Real.exp (-J*c*d/2) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hJ (sub_nonneg.mpr h)]

/-- Numerator and denominator retain the linked potential; the denominator
lower envelope incurs its own exponent, not a total variation error. -/
theorem normalize_exponential (x y u : ℝ)
    (hx : u ≤ Real.exp x) :
    u / Real.exp (-y) ≤ Real.exp (x+y) := by
  rw [Real.exp_add]
  have hz : 0 < Real.exp (-y) := Real.exp_pos _
  apply (div_le_iff₀ hz).2
  rw [mul_assoc, Real.exp_neg, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos y)), mul_one]
  exact hx

/-- The positive-shift gain: the inverse-support inflation has a factor
(1-s), even when the row interaction majorant is fixed rather than vanishing. -/
theorem loss_telescoping (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (n : ℕ) : 1-s^n ≤ (n:ℝ)*(1-s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : s^n ≤ 1 := pow_le_one₀ hs hs1
    have hmul : s^n*(1-s) ≤ 1*(1-s) :=
      mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hs1)
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [ih, hmul]

theorem relative_loss (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (n : ℕ) :
    (s⁻¹)^n-1 ≤ (n:ℝ)*(1-s)*(s⁻¹)^n := by
  have hi := loss_telescoping s hs.le hs1 n
  have hsp : 0 < (s⁻¹)^n := pow_pos (inv_pos.mpr hs) n
  have hh := mul_le_mul_of_nonneg_right hi hsp.le
  have hprod : s^n * (s⁻¹)^n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hs), one_pow]
  rw [sub_mul, one_mul, hprod] at hh
  exact hh

#print axioms loss_telescoping
#print axioms relative_loss
#print axioms support_budget
#print axioms union_le_lengths
#print axioms inverse_support_budget
#print axioms half_contraction
#print axioms normalize_exponential
end D06Packed138
