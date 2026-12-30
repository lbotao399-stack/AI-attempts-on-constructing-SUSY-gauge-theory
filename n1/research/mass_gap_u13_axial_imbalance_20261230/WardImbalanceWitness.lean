import XuGap.WardImbalanceKernel

/-!
# A large sum forces a positive off-diagonal frequency
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem row_cap {n i : ℕ} (hi : i ∈ Finset.range n) {q : ℝ} (hq : 0 ≤ q)
    (f : ℕ → ℝ) (hd : f i = 1)
    (h : ∀ j ∈ Finset.range n, i ≠ j → f j ≤ q) :
    ∑ j ∈ Finset.range n, f j ≤ (n:ℝ)*q+1 := by
  have hf (j : ℕ) (hj : j ∈ Finset.range n) : f j ≤ q + (if i = j then 1 else 0) := by
    by_cases h₀ : i = j
    · subst j
      simp [hd,hq]
    rw [if_neg h₀,add_zero]
    exact h j hj h₀
  apply le_trans (Finset.sum_le_sum hf)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hi,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]

theorem frequency {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (f : ℕ → ℕ → ℝ)
    (hd : ∀ i, f i i = 1)
    (hs : (n:ℝ)^2*q+n < ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j) :
    ∃ i ∈ Finset.range n, ∃ j ∈ Finset.range n, i ≠ j ∧ q < f i j := by
  by_contra! h
  have hb := Finset.sum_le_sum
    (fun i hi => row_cap (n := n) hi hq (f i) (hd i) (h i hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hb
  linarith only [hs,hb]

#print axioms XuGap.WardImbalance.row_cap
#print axioms XuGap.WardImbalance.frequency

end XuGap.WardImbalance
