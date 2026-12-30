import XuGap.WardDeflatedGain

/-!
# Sum the column gain before taking any determinant coefficients
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem shifted_balance (t : ℝ) (h : IsUnit (shifted A t).det) :
    1 - (t:ℂ) • ((shifted A t)⁻¹ * (Aᴴ * A)) = (shifted A t)⁻¹ := by
  have he := Matrix.nonsing_inv_mul (shifted A t) h
  change (shifted A t)⁻¹ * (1 + (t:ℂ) • (Aᴴ * A)) = 1 at he
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at he
  exact sub_eq_of_eq_add he.symm

theorem weighted_gram (t : ℝ) (h : IsUnit (shifted A t).det) :
    Aᴴ * belowShift A t * A = Aᴴ * A * (shifted A t)⁻¹ := by
  calc
    _ = Aᴴ * A * (1 - (t:ℂ) • ((shifted A t)⁻¹ * (Aᴴ * A))) := by
      rw [belowShift,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [shifted_balance A t h]

theorem sum_gain (t : ℝ) (h : IsUnit (shifted A t).det) :
    ∑ i, (energy (column A i):ℂ) * (shifted (remove A (column A i)) t).det =
      (shifted A t).det * (Aᴴ * A * (shifted A t)⁻¹).trace := by
  simp_rw [gain A t h,column_form,weighted_gram _ _ h]
  rw [← Finset.mul_sum]
  rfl

#print axioms XuGap.WardDeflated.shifted_balance
#print axioms XuGap.WardDeflated.weighted_gram
#print axioms XuGap.WardDeflated.sum_gain

end XuGap.WardDeflated
