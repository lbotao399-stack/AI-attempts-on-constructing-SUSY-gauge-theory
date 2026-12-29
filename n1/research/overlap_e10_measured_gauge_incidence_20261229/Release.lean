import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

open Finset

variable {ι α : Type*}

/-- Scalar left at a cut, with the preceding extractions already made. -/
theorem scalar_at_cut {V : Type*} [AddCommGroup V] (D : Finset ι)
    (raw before : ι → V) (after : V) (exactCut : ∑ i ∈ D, raw i =
      (∑ i ∈ D, before i) + after) :
    ∑ i ∈ D, (before i - raw i) = -after := by
  rw [sum_sub_distrib, exactCut]
  abel

/-- An interval need not have the same end for every row.
    The indicator can encode any set of used scales. -/
theorem active_factors (H : Finset ι) (I : Finset α) (A : ℕ)
    (L : α → ℝ) (u : ι → α → ℕ) (m : ℝ) :
    (∏ i ∈ H, (m * ∏ k ∈ I, L k ^ u i k) ^ A) =
      m ^ (A * H.card) * ∏ k ∈ I, L k ^ (A * ∑ i ∈ H, u i k) := by
  simp_rw [mul_pow]
  rw [prod_mul_distrib, prod_const, ← pow_mul]
  congr 1
  simp_rw [← prod_pow]
  rw [prod_comm]
  apply prod_congr rfl
  intro k _
  rw [prod_pow, prod_pow_eq_pow_sum, ← pow_mul, Nat.mul_comm]

theorem layer_price {L c e : ℝ} (A p n : ℕ)
    (hL : 1 ≤ L) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hn : n ≤ p) (hcount : c ≤ L ^ (4 * p))
    (hfail : L ^ ((A + 4) * p) * e ≤ 1) :
    L ^ (A * n) * c * e ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hL (Nat.mul_le_mul_left A hn)) hcount hc
       (pow_nonneg (le_trans zero_le_one hL) _)) he) ?_
  rw [← pow_add, ← Nat.add_mul]
  exact hfail

/-- Comparison with the finite family of omitted levels.
    No odd-charge factor is needed. -/
theorem omitted_levels (I : Finset α) (skip : α → Prop) [DecidablePred skip]
    (f : α → ℝ) (C : ℝ) (hf : ∀ k ∈ I, 0 ≤ f k)
    (hbudget : ∀ k ∈ I, skip k → f k ≤ C)
    (hfail : ∀ k ∈ I, ¬ skip k → f k ≤ 1) :
    (∏ k ∈ I, f k) ≤ C ^ (I.filter skip).card := by
  rw [← prod_const, prod_filter]
  apply prod_le_prod hf
  intro k hk
  split
  · exact hbudget k hk ‹_›
  · exact hfail k hk ‹_›

theorem first_level_power (r T L : ℝ) (A p : ℕ)
    (hr : 0 ≤ r) (h : r ≤ T * L) :
    r ^ (4 * p) * r ^ (A * p) ≤ T ^ ((A + 4) * p) * L ^ ((A + 4) * p) := by
  rw [← pow_add, add_comm (4 * p), ← Nat.add_mul, ← mul_pow]
  exact pow_le_pow_left₀ hr h _

#print axioms Overlap.GaugeIncidence.scalar_at_cut
#print axioms Overlap.GaugeIncidence.active_factors
#print axioms Overlap.GaugeIncidence.layer_price
#print axioms Overlap.GaugeIncidence.omitted_levels
#print axioms Overlap.GaugeIncidence.first_level_power

end Overlap.GaugeIncidence
