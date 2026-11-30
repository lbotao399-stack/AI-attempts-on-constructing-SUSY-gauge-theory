import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RawDobrushin

/-- A chain changing exterior coordinates one at a time pays its total
endpoint probability distance. Instantiate with total-variation metric. -/
theorem chain_triangle {M : Type*} [PseudoMetricSpace M]
    (x : ℕ → M) (n : ℕ) : dist (x 0) (x n) ≤
    ∑ k ∈ Finset.range n, dist (x k) (x (k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (dist_triangle (x 0) (x n) (x (n+1))).trans (add_le_add_left ih _)

/-- Two disjoint sets of exterior coordinate costs each dominate the same
endpoint change. Hence the full row costs at least twice that distance. -/
theorem disjoint_row_lower {ι : Type*} [DecidableEq ι]
    (s t r : Finset ι) (f : ι → ℝ) (a : ℝ)
    (hst : Disjoint s t) (hsr : s ⊆ r) (htr : t ⊆ r)
    (hf : ∀ i, 0 ≤ f i) (hs : a ≤ ∑ i ∈ s, f i)
    (ht : a ≤ ∑ i ∈ t, f i) : 2*a ≤ ∑ i ∈ r, f i := by
  have hu : s ∪ t ⊆ r := Finset.union_subset hsr htr
  calc
    2*a = a+a := by ring
    _ ≤ (∑ i ∈ s, f i) + (∑ i ∈ t, f i) := add_le_add hs ht
    _ = ∑ i ∈ s ∪ t, f i := (Finset.sum_union hst).symm
    _ ≤ ∑ i ∈ r, f i := Finset.sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => hf i)

/-- Secant bound of the positive part, before integration. -/
theorem positive_part_secant (a b r : ℝ) (ha : a ≤ 1) (hb : 1 ≤ b)
    (h : a < b) (hr₁ : a ≤ r) (hr₂ : r ≤ b) :
    max 0 (r-1) ≤ (b-1)*(r-a)/(b-a) := by
  have hd : 0 < b-a := sub_pos.mpr h
  apply (le_div_iff₀ hd).2
  by_cases hr : r ≤ 1
  · rw [max_eq_left (sub_nonpos.mpr hr)]
    exact (zero_mul (b-a)).symm ▸ mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr₁)
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hr))]
    have hh : 0 ≤ (1-a)*(b-r) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr₂)
    nlinarith

/-- Ratio algebra: s is the square root of the ratio bound. This is the
sharp secant optimum, equal to tanh(log(s²)/4). -/
theorem ratio_secant_bound (a b s : ℝ) (_ha : 0<a) (ha₁ : a≤1)
    (hb : 1≤b) (hs : 1≤s) (hab : a<b) (hRatio : b≤s^2*a) :
    (1-a)*(b-1)/(b-a) ≤ (s-1)/(s+1) := by
  have hd₁ : 0 < b-a := sub_pos.mpr hab
  have hd₂ : 0 < s+1 := by linarith
  apply (div_le_div_iff₀ hd₁ hd₂).2
  by_cases hsign : 0 ≤ a*s+a-2
  · have h₁ : 0 ≤ (a*s+a-2)*(b-1) := mul_nonneg hsign (sub_nonneg.mpr hb)
    have h₂ : 0 ≤ (s-1)*(1-a) := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha₁)
    nlinarith
  · have h₁ : 0 ≤ (2-a*s-a)*(s^2*a-b) := mul_nonneg (by linarith) (sub_nonneg.mpr hRatio)
    have h₂ : 0 ≤ (s+1)*(a*s-1)^2 := mul_nonneg hd₂.le (sq_nonneg _)
    nlinarith

#print axioms chain_triangle
#print axioms disjoint_row_lower
#print axioms positive_part_secant
#print axioms ratio_secant_bound

end RawDobrushin
