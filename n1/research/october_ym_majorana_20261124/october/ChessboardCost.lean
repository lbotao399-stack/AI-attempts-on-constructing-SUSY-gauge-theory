-- SPDX-License-Identifier: Apache-2.0
import YM.Cells.Certificate
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Lattice Wilson Cells
open scoped Topology BigOperators

/-- Each physical cell insertion pays its own fully disseminated pure-law cost. -/
theorem wilson_cell_cost {n : Side} {G : Gauge} (T : Tiling n) {β : ℝ} (hβ : 0 ≤ β)
    (F : T.Cell → Config G n → ℂ) (q : T.Cell → ℝ)
    (hF : ∀ i, Interior (T.chamber 0) (F i)) (hq : ∀ i, 0 ≤ q i)
    (hfull : ∀ i, T.rootPower β (fun _ => F i) ≤ (q i) ^ Fintype.card T.Cell) :
    T.rootPower β F ≤ ∏ i, q i := by
  refine ((Cells.laws G n β hβ).inequality T F hF).trans ?_
  apply Finset.prod_le_prod
  · intro i _
    exact T.root_nonneg β (F i)
  · intro i _
    have h := hfull i
    rw [← T.powering β (F i)] at h
    exact (pow_le_pow_iff_left₀ (T.root_nonneg β (F i)) (hq i)
      (Fintype.card_ne_zero (α := T.Cell))).mp h

/-- Volume-rate inputs on each constant array give the sum of the single-cell exponents. -/
theorem wilson_cell_exponential_cost {n : Side} {G : Gauge} (T : Tiling n)
    {β : ℝ} (hβ : 0 ≤ β) (F : T.Cell → Config G n → ℂ) (cost : T.Cell → ℝ)
    (hF : ∀ i, Interior (T.chamber 0) (F i))
    (hfull : ∀ i, T.rootPower β (fun _ => F i) ≤
      Real.exp (-(Fintype.card T.Cell : ℝ) * cost i)) :
    T.rootPower β F ≤ Real.exp (-(∑ i, cost i)) := by
  calc
    T.rootPower β F ≤ ∏ i, Real.exp (-(cost i)) := by
      apply wilson_cell_cost T hβ F _ hF (fun i => (Real.exp_pos _).le)
      intro i
      rw [← Real.exp_nat_mul]
      simpa only [mul_neg, neg_mul] using hfull i
    _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Absolute error of the finite expansion in the marked cells, including its constant term. -/
theorem marked_partition_error {ι : Type*} [Fintype ι] {q : ℝ}
    (terms : Finset ι → ℂ) (h0 : terms ∅ = 1)
    (h : ∀ s : Finset ι, ‖terms s‖ ≤ q ^ s.card) :
    ‖(∑ s : Finset ι, terms s) - 1‖ ≤ (1+q) ^ Fintype.card ι - 1 := by
  classical
  have prod : (1+q) ^ Fintype.card ι = ∑ s : Finset ι, q ^ s.card := by
    simpa using (Finset.prod_one_add (R := ℝ) (f := fun _ : ι => q) Finset.univ)
  have e : (∅ : Finset ι) ∈ (Finset.univ : Finset (Finset ι)) := Finset.mem_univ _
  have eu := Finset.sum_erase_add (Finset.univ : Finset (Finset ι)) terms e
  have er := Finset.sum_erase_add (Finset.univ : Finset (Finset ι))
      (fun s : Finset ι => q ^ s.card) e
  rw [h0] at eu
  rw [← eu, add_sub_cancel_right, prod, ← er]
  simp only [Finset.card_empty, pow_zero, add_sub_cancel_right]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun s _ => h s))
end YM.OctoberReview

#print axioms YM.OctoberReview.wilson_cell_cost
#print axioms YM.OctoberReview.wilson_cell_exponential_cost
#print axioms YM.OctoberReview.marked_partition_error
