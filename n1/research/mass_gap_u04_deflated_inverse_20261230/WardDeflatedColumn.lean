import XuGap.WardDeflatedDistance
import XuGap.WardDefectFloor

/-!
# A physical column and its squared length
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def axis (i : I) : Matrix I Unit ℂ := Matrix.of fun j _ => if j = i then 1 else 0

def column (i : I) := A * axis i

omit [DecidableEq I] in
theorem unit_inner (c : Matrix I Unit ℂ) : (energy c : ℂ) = (cᴴ * c) () () := by
  rw [energy_eq,Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_unique,Matrix.conjTranspose_apply,Complex.star_def,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [DecidableEq I] in
theorem energy_zero_col (c : Matrix I Unit ℂ) (h : energy c = 0) : c = 0 := by
  have he : cᴴ * c = 0 := by
    ext i j
    cases i; cases j
    rw [← unit_inner,h,Complex.ofReal_zero,Matrix.zero_apply]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp he

theorem at_axis (i : I) : ((axis i)ᴴ * A * axis i) () () = A i i := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,axis]

theorem column_form (F : Matrix I I ℂ) (i : I) :
    ((column A i)ᴴ * F * column A i) () () = (Aᴴ * F * A) i i := by
  rw [← at_axis (Aᴴ * F * A), column, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem energy_columns : (∑ i, energy (column A i)) = energy A := by
  rw [← energy_adjoint A,energy,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := column_form A 1 i
  rw [Matrix.mul_one,Matrix.mul_one,← unit_inner] at h
  simpa only [Complex.ofReal_re, Matrix.diag_apply, Matrix.conjTranspose_conjTranspose] using congrArg Complex.re h

#print axioms XuGap.WardDeflated.axis
#print axioms XuGap.WardDeflated.column
#print axioms XuGap.WardDeflated.unit_inner
#print axioms XuGap.WardDeflated.energy_zero_col
#print axioms XuGap.WardDeflated.at_axis
#print axioms XuGap.WardDeflated.column_form
#print axioms XuGap.WardDeflated.energy_columns

end XuGap.WardDeflated
