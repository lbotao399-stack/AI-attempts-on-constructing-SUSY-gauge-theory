import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06WholeHeat145

/-- Spectral-form Markov inequality, with full discrete measure and a genuine
threshold filter; finite spectral weights need not be probability-normalized. -/
theorem spectralTail {ι : Type*} [DecidableEq ι] (s : Finset ι) (energy mass : ι → ℝ)
    (cut : ℝ) (nonnegE : ∀ i ∈ s, 0 ≤ energy i)
    (nonnegM : ∀ i ∈ s, 0 ≤ mass i) :
    cut * ∑ i ∈ s.filter (fun i => cut < energy i), mass i ≤ ∑ i ∈ s, energy i * mass i := by
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ s.filter (fun i => cut < energy i), cut * mass i
        ≤ ∑ i ∈ s.filter (fun i => cut < energy i), energy i * mass i := by
          apply Finset.sum_le_sum
          intro i hi
          have hm := Finset.mem_filter.mp hi
          exact mul_le_mul_of_nonneg_right (le_of_lt hm.2) (nonnegM i hm.1)
    _ ≤ ∑ i ∈ s, energy i * mass i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro i hi _
          exact mul_nonneg (nonnegE i hi) (nonnegM i hi)

/-- Exact low/high splitting squared budget, avoiding any inference that a
restricted comparison alone controls all input data. -/
theorem blockPrice (lo hi u v : ℝ) :
    (lo^2+hi^2)*(u^2+v^2) - (lo*u+hi*v)^2 = (lo*v-hi*u)^2 := by ring

/-- Simple semigroup smoothing price on each positive eigenvalue, from eˣ ≥x. -/
theorem heatPrice (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos x)).2
  have h := Real.add_one_le_exp x
  linarith

#print axioms spectralTail
#print axioms blockPrice
#print axioms heatPrice

end D06WholeHeat145
