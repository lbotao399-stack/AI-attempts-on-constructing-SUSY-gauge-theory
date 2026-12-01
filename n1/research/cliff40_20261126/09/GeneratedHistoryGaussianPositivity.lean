import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open BigOperators
namespace GeneratedHistoryGaussianPositivity

theorem scalar_schur (a b d : ℝ) (hd : 0 < d) :
    d * (a+b)^2 ≤ (1+d)*(a^2 + d*b^2) := by
  nlinarith [sq_nonneg (a-d*b)]

theorem invariant_margin (d L : ℝ) (hd : 0 < d) (h2 : d ≤ 2) (hL : 3 ≤ L) :
    d ≤ L*d/(1+d) := by
  apply (le_div_iff₀ (by positivity : 0 < 1+d)).2
  nlinarith [mul_nonneg hd.le (show 0 ≤ L-(1+d) by linarith)]

theorem strict_margin (d L : ℝ) (hd : 0 < d) (hL : 0 < L) :
    0 < L*d/(1+d) := by positivity

theorem next_monotone (d e L : ℝ) (hd : 0 < d) (hde : d ≤ e) (hL : 0 ≤ L) :
    L*d/(1+d) ≤ L*e/(1+e) := by
  have he : 0 < e := lt_of_lt_of_le hd hde
  apply (div_le_div_iff₀ (by positivity : 0 < 1+d) (by positivity : 0 < 1+e)).2
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hde)]

theorem weighted_positive {ι : Type*} (s : Finset ι) (b f : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hf : ∀ i ∈ s, 0 < f i)
    (h : ∃ i ∈ s, 0 < b i) :
    0 < ∑ i ∈ s, b i * f i := by
  obtain ⟨i, his, hi⟩ := h
  exact lt_of_lt_of_le (mul_pos hi (hf i his))
    (Finset.single_le_sum (fun j hjs => mul_nonneg (hb j hjs) (hf j hjs).le) his)

theorem weighted_gap {ι : Type*} (s : Finset ι) (b f : ι → ℝ) (d : ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hf : ∀ i ∈ s, d ≤ f i)
    (hn : ∑ i ∈ s, b i = 1) :
    d ≤ ∑ i ∈ s, b i * f i := by
  calc
    d = (∑ i ∈ s, b i) * d := by rw [hn, one_mul]
    _ = ∑ i ∈ s, b i * d := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ s, b i * f i := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hb i hi)
#print axioms scalar_schur
#print axioms invariant_margin
#print axioms strict_margin
#print axioms next_monotone
#print axioms weighted_positive
#print axioms weighted_gap
end GeneratedHistoryGaussianPositivity
