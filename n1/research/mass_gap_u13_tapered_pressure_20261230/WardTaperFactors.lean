import XuGap.WardTaperWeights

/-!
# Exact slotwise factors and the physical relative displacement
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {a h : I → ℝ}

theorem right_rem (ha : ∀ i, a i < 1) :
    right a h * rem a = scale a h := by
  rw [right,rem,diag_mul,scale]
  apply congrArg diag
  funext i
  exact div_mul_cancel₀ _ (sub_pos.mpr (ha i)).ne'

theorem right_scale (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    right a h * scale a h = diag h := by
  rw [right,scale,diag_mul]
  apply congrArg diag
  funext i
  rw [div_mul_eq_mul_div, ← sq, width_sq ha hh, mul_div_cancel_left₀ _ (sub_pos.mpr (ha i)).ne']

theorem scale_left (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    scale a h * left a h = rem a := by
  rw [scale,left,diag_mul,rem]
  apply congrArg diag
  funext i
  rw [slope,mul_div_cancel₀ _ (width_pos ha hh i).ne']

theorem left_right (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    left a h * right a h = 1 := by
  rw [left,right,diag_mul]
  have hprod : (fun i => slope a h i * (width a h i / (1-a i))) = (fun _ => 1) := by
    funext i
    rw [slope,div_mul_div_cancel₀ (width_pos ha hh i).ne',
      div_self (sub_pos.mpr (ha i)).ne']
  rw [hprod]
  simp [diag]

def relative (a h : I → ℝ) (X : Matrix I I ℂ) := left a h * X * left a h

theorem factor (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (X : Matrix I I ℂ) :
    rem a * X = scale a h * relative a h X * right a h := by
  rw [relative,Matrix.mul_assoc,Matrix.mul_assoc _ (left a h),left_right ha hh,
    Matrix.mul_one,← Matrix.mul_assoc,scale_left ha hh]

#print axioms XuGap.WardTaper.right_rem
#print axioms XuGap.WardTaper.right_scale
#print axioms XuGap.WardTaper.scale_left
#print axioms XuGap.WardTaper.left_right
#print axioms XuGap.WardTaper.relative
#print axioms XuGap.WardTaper.factor

end XuGap.WardTaper
