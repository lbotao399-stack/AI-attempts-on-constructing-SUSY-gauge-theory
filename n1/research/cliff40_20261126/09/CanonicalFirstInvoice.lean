import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
namespace CanonicalFirstInvoice
open scoped BigOperators

/-- Actual startup tails: no nonzero pair with an omitted mate if the
only potentially nonzero row is the retained index zero. -/
theorem single_row_tail {R : ℕ} (ell : ℕ → ℝ) (len : ℕ → ℕ)
    (h : ∀ i, i ≠ 0 → ell i = 0) (hR : len 0 ≤ R)
    (i j : ℕ) (kept : Bool) :
    (if (¬(len i ≤ R ∧ len j ≤ R)) ∧ kept = true
      then ell i * ell j / 2 else 0) = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i; subst j; simp [hR]
    · simp [h j hj]
  · simp [h i hi]

/-- Actual SU2 curvature surplus is bounded by one-sixteenth
of chord to the sixth power; q = chord^2 = 2(1-a). -/
theorem su2_surplus_bound (a q : ℝ) (ha : -1 ≤ a) (ha1 : a ≤ 1)
    (hq : q = 2*(1-a)) :
    0 ≤ 1-a-(1-a^2)/2-(1-a^2)^2/8 ∧
    1-a-(1-a^2)/2-(1-a^2)^2/8 ≤ q^3/16 := by
  have h : 1-a-(1-a^2)/2-(1-a^2)^2/8 = (1-a)^3*(a+3)/8 := by ring
  rw [h,hq]
  have h0 : 0 ≤ (1-a)^3 := pow_nonneg (sub_nonneg.mpr ha1) _
  constructor
  · exact div_nonneg (mul_nonneg h0 (by linarith)) (by norm_num)
  · have ht := mul_le_mul_of_nonneg_left (show a+3 ≤ 4 by linarith) h0
    nlinarith [show (2*(1-a))^3 = 8*(1-a)^3 by ring]

/-- Shared seed support: any two short-word witness distances and
the enlarged read radius are paid by the old packet halo. -/
theorem seed_containment (d_read d_anchor d_halo ellB : ℕ)
    (h : d_read + d_anchor ≤ d_halo) (h' : d_halo ≤ ellB) :
    d_read+d_anchor ≤ ellB := h.trans h'

/-- Union cost over atoms assigned to a seed, with every actual read
in the corresponding one fixed seed read-set. -/
theorem union_seed_card {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (T : ι → Finset κ) (M : ℕ)
    (h : ∀ i ∈ s, (T i).card ≤ M) :
    (s.biUnion T).card ≤ s.card*M := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ i ∈ s, M := Finset.sum_le_sum h
    _ = _ := by simp

/-- The log alarm fee is paid from one joint square-root event using
the two native multiplicity bills; no independent alarm product. -/
theorem shared_alarm_log (A W n m : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (h : W ≤ A/32) :
    -(A*(n/4+m/16)) + W*(n+m) ≤ -A*(n/8+m/32) := by
  have hx := mul_le_mul_of_nonneg_right h (add_nonneg hn hm)
  nlinarith [mul_nonneg hA hn]

/-- Per-flag gain pays all native cover and read logarithmic costs. -/
theorem flag_log_fee (m gain fee support length target : ℝ)
    (hm : 0 ≤ m) (h : fee + support + length + target ≤ gain) :
    Real.exp ((fee+support+length-gain)*m) ≤ Real.exp (-target*m) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) hm

/-- Countable geometric comparison is verified at every finite partial sum;
the simple bound is independent of the truncation. -/
theorem finite_animals_bound (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/2) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, q^(i+1)) ≤ 2*q := by
  intro n
  have H : ∀ m : ℕ, (∑ i ∈ Finset.range m, q^i) ≤ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', ← Finset.mul_sum]
        have hh := mul_le_mul_of_nonneg_left ih h0
        linarith
  simp_rw [pow_succ']
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (H n) h0 |>.trans_eq (mul_comm _ _)

#print axioms single_row_tail
#print axioms su2_surplus_bound
#print axioms seed_containment
#print axioms union_seed_card
#print axioms shared_alarm_log
#print axioms flag_log_fee
#print axioms finite_animals_bound
end CanonicalFirstInvoice
