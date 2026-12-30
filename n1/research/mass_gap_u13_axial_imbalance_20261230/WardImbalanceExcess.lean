import XuGap.WardImbalanceExponential

/-!
# A two-sided finite difference with relative control
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def cost (x : ℝ) := Real.exp x + Real.exp (-x) - 2

def term (x : ℝ) (n : ℕ) := (x^n + (-x)^n) / (n.factorial:ℝ)

theorem term_nn (x : ℝ) (n : ℕ) : 0 ≤ term x n := by
  rcases Nat.even_or_odd n with h|h
  · rw [term,h.neg_pow]
    exact div_nonneg (add_nonneg (h.pow_nonneg _) (h.pow_nonneg _)) (by positivity)
  · rw [term,h.neg_pow,add_neg_cancel,zero_div]

theorem series (x : ℝ) :
    HasSum (term x) (Real.exp x + Real.exp (-x)) := by
  rw [Real.exp_eq_exp_ℝ]
  unfold term
  simpa only [add_div] using
    (NormedSpace.expSeries_div_hasSum_exp ℝ x).add
      (NormedSpace.expSeries_div_hasSum_exp ℝ (-x))

theorem leading (x : ℝ) : term x 2 = x^2 := by
  norm_num [term,Nat.factorial]

theorem cost_series (x : ℝ) : HasSum (fun n => term x (n+2)) (cost x) := by
  have he : (∑ i ∈ Finset.range 2, term x i) = 2 := by
    norm_num [term,Finset.sum_range_succ]
  rw [cost,← he]
  exact (hasSum_nat_add_iff' (f := term x) 2).mpr (series x)

theorem cost_lower (x : ℝ) : x^2 ≤ cost x := by
  have h := sum_le_hasSum ({0} : Finset ℕ) (fun i _ => term_nn x (i+2)) (cost_series x)
  simpa [leading] using h

#print axioms XuGap.WardImbalance.cost
#print axioms XuGap.WardImbalance.term
#print axioms XuGap.WardImbalance.term_nn
#print axioms XuGap.WardImbalance.series
#print axioms XuGap.WardImbalance.leading
#print axioms XuGap.WardImbalance.cost_series
#print axioms XuGap.WardImbalance.cost_lower

end XuGap.WardImbalance
