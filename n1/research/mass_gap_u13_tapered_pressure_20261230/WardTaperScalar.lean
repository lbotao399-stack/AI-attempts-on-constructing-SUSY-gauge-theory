import XuGap.WardTaperGeometric

/-!
# A quadratic pressure estimate for the entire finite family of scalar receipts
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardTaper

theorem scalar_profile {I K : Type*} [Fintype I] [Fintype K]
    {c : ℕ → I → K → ℝ} {s : ℕ → I → K → List ℝ} {x : I → ℝ}
    {q r B τ m : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hqr : q*r < 1)
    (hb : 0 ≤ B) (ht : 0 < τ) (hm : 0 ≤ m) (hx : ∀ i, 0 ≤ x i) (n : ℕ)
    (hc : ∀ j < n, ∀ i k, 0 ≤ c j i k)
    (hn : ∀ j < n, ∀ i k, s j i k ≠ [])
    (hs : ∀ j < n, ∀ i k, ∀ v ∈ s j i k, 0 ≤ v ∧ v ≤ max (x i) m)
    (hu : ∀ j < n, ∀ i, receipt (c j i) (x i) (s j i) ≤ B*q^j*x i)
    (he : ∀ j < n, ∀ i, max (x i) m ≤ τ/r^j →
      enlarged (c j i) (τ/r^j) (s j i) ≤ B*q^j*(τ/r^j)) :
    ∑ j ∈ Finset.range n, ∑ i, receipt (c j i) (x i) (s j i) ≤
      B/τ/(1-q*r) * ((∑ i, x i^2) + m * ∑ i, x i) := by
  refine profile_sum hq hr hqr hb ht hm hx n (fun i j hj => ?_)
  exact two_names (hc j hj i) (hx i) hm (mul_nonneg hb (pow_nonneg hq j))
    (div_pos ht (pow_pos hr j)) (hn j hj i) (hs j hj i) (hu j hj i) (he j hj i)

#print axioms XuGap.WardTaper.scalar_profile

end XuGap.WardTaper
