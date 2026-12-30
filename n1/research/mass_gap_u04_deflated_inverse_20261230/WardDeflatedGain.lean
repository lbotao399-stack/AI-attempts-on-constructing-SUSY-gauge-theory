import XuGap.WardDeflatedProject
import XuGap.WardDeflatedDetStep

/-!
# A weighted column update removes the apparent pole at zero length
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def shifted (t : ℝ) := 1 + (t:ℂ) • (Aᴴ * A)

def belowShift (t : ℝ) := 1 - (t:ℂ) • (A * (shifted A t)⁻¹ * Aᴴ)

theorem shift_update (t : ℝ) (c : Matrix I Unit ℂ) :
    shifted (remove A c) t = shifted A t + (Aᴴ * c) *
      ((-(t:ℂ) * (energy c:ℂ)⁻¹) • (cᴴ * A)) := by
  rw [shifted,gram_removed,discard,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,shifted,smul_sub,smul_smul,
    neg_mul,neg_smul,Matrix.mul_assoc Aᴴ c,Matrix.mul_assoc Aᴴ (c*cᴴ),
    Matrix.mul_assoc c]
  abel

theorem gain (t : ℝ) (h : IsUnit (shifted A t).det) (c : Matrix I Unit ℂ) :
    (energy c:ℂ) * (shifted (remove A c) t).det =
      (shifted A t).det * (cᴴ * belowShift A t * c) () () := by
  by_cases hz : energy c = 0
  · rw [hz,Complex.ofReal_zero,zero_mul,energy_zero_col c hz,Matrix.mul_zero,Matrix.zero_apply,
      mul_zero]
  have hn : (energy c:ℂ) ≠ 0 := by exact_mod_cast hz
  rw [shift_update,det_update _ _ _ h,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,belowShift,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,← unit_inner]
  simp only [Matrix.mul_assoc]
  field_simp
  ring_nf
  exact .inl trivial

#print axioms XuGap.WardDeflated.shifted
#print axioms XuGap.WardDeflated.belowShift
#print axioms XuGap.WardDeflated.shift_update
#print axioms XuGap.WardDeflated.gain

end XuGap.WardDeflated
