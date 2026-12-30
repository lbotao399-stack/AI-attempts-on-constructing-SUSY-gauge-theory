import XuGap.WardTaperEntries

/-!
# A quadratic estimate from an actual endpoint kernel majorant
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {E I : Type*} [Fintype E] [Fintype I]

def column (J : I → E → ℝ) (r : I → ℝ) (e : E) := ∑ i, r i * J i e

theorem schur_row {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (d : E → ℝ) {C : ℝ}
    (hc : ∑ e, w e ≤ C) :
    (∑ e, w e * d e) ^ 2 ≤ C * ∑ e, w e * d e ^ 2 := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun e => Real.sqrt (w e)) (fun e => Real.sqrt (w e) * d e)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)))

theorem column_square (J : I → E → ℝ) (r : I → ℝ) (d : E → ℝ) :
    (∑ i, ∑ j, r i * (∑ e, J i e * J j e * d e ^ 2) * r j) =
      ∑ e, (d e * column J r e) ^ 2 := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [column,sq (d e * _)]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms XuGap.WardTaper.column
#print axioms XuGap.WardTaper.schur_row
#print axioms XuGap.WardTaper.column_square

end XuGap.WardTaper
