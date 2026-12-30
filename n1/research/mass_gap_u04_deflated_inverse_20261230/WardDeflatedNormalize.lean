import XuGap.WardDeflatedInverse

/-!
# Dividing each degree by the positive unshifted weight
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem slot_cancel {i : I} (h : 0 < levels A i) (b : ℝ) :
    slots A b i * levels A i ^ 2 = b^(2*2) := by
  rw [slots,scaled,← mul_pow,mul_assoc,inv_mul_cancel₀ h.ne',mul_one,← pow_mul]

theorem one_quotient (ha : ∀ i, 0 < levels A i) (b : ℝ) (u : Finset I) :
    item (slots A b) u * pressure A 2 0 ^ 8 = monomial A 2 b u := by
  rw [vacuum_power,← Finset.prod_mul_prod_compl u,← mul_assoc,item,
    ← Finset.prod_mul_distrib,monomial_formula]
  congr 1
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ => slot_cancel _ (ha i) _

theorem through_quotient (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ) :
    totalThrough (slots A b) q * pressure A 2 0 ^ 8 = reference A 2 q b ^ 8 := by
  rw [totalThrough,Finset.sum_mul,
    show 8 = 4*2 by decide,reference_pow A 2 q b (by decide),retained]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u.card ≤ q
  · rw [if_pos h,if_pos h]
    exact one_quotient _ ha _ _
  simp [h]

#print axioms XuGap.WardDeflated.slot_cancel
#print axioms XuGap.WardDeflated.one_quotient
#print axioms XuGap.WardDeflated.through_quotient

end XuGap.WardDeflated
