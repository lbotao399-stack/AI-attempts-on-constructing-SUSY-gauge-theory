import XuGap.WardDeflatedNormalize

/-!
# A continuous product of best approximation errors
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def rankProduct (q : ℕ) := ∏ k ∈ Finset.range q, rankCost A k

def rankValue (q : ℕ) := rankProduct A q ^ ((8:ℝ)⁻¹)

omit [DecidableEq I] in
theorem rankProduct_ge (q : ℕ) : 1 ≤ rankProduct A q := by
  induction q with
  | zero => simp [rankProduct]
  | succ q ih =>
    rw [rankProduct,Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih (rankCost_one A q)

omit [DecidableEq I] in
theorem rankValue_nn (q : ℕ) : 0 ≤ rankValue A q :=
  Real.rpow_nonneg (zero_le_one.trans (rankProduct_ge _ _)) _

omit [DecidableEq I] in
theorem rankValue_power (q : ℕ) : rankValue A q ^ 8 = rankProduct A q := by
  unfold rankValue
  simpa using Real.rpow_inv_natCast_pow (x := rankProduct A q)
    (zero_le_one.trans (rankProduct_ge _ _)) (by decide : (8:ℕ) ≠ 0)

omit [DecidableEq I] in
theorem rankValue_cont (q : ℕ) :
    Continuous (fun B : Matrix I I ℂ => rankValue B q) := by
  have h : Continuous (fun B : Matrix I I ℂ => rankProduct B q) :=
    continuous_finset_prod _ fun k _ => rankCost_cont k
  exact h.rpow_const (fun _ => Or.inr (by positivity))

variable [Nonempty I]

theorem inverse_product (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ) :
    rankProduct (resolvent A b) q = stack (slots A b) q := by
  rw [rankProduct,stack]
  exact Finset.prod_congr rfl fun k _ => inverse_cost _ _ ha k

#print axioms XuGap.WardDeflated.rankProduct
#print axioms XuGap.WardDeflated.rankValue
#print axioms XuGap.WardDeflated.rankProduct_ge
#print axioms XuGap.WardDeflated.rankValue_nn
#print axioms XuGap.WardDeflated.rankValue_power
#print axioms XuGap.WardDeflated.rankValue_cont
#print axioms XuGap.WardDeflated.inverse_product

end XuGap.WardDeflated
