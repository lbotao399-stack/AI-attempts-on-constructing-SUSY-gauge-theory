import XuGap.WardDefectScale

/-!
# Left and right orthogonal defects have the same trace
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.ActualU1PolaritySpectralU01
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℂ)

def green := partialSolve A * Aᴴ

def outside := 1 - A * green A

theorem green_right : green A * A = 1 - nullSpace A := by
  rw [green, Matrix.mul_assoc, partial_right]

theorem green_recover : A * green A * A = A := by
  rw [Matrix.mul_assoc,green_right,Matrix.mul_sub,Matrix.mul_one,null_right,sub_zero]

omit [Nonempty I] in
theorem outside_star : (outside A)ᴴ = outside A := by
  have hg : (partialSolve A)ᴴ = partialSolve A := self_spec A _
  rw [outside,green,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hg,Matrix.mul_assoc]

theorem outside_square : outside A * outside A = outside A := by
  rw [outside,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,green_recover,sub_self,sub_zero]

theorem outside_trace : (outside A).trace = (missing A:ℂ) := by
  rw [outside,Matrix.trace_sub,Matrix.trace_mul_comm,green_right,Matrix.trace_sub,
    sub_sub_cancel,null_trace]

#print axioms XuGap.WardDefect.green
#print axioms XuGap.WardDefect.outside
#print axioms XuGap.WardDefect.green_right
#print axioms XuGap.WardDefect.green_recover
#print axioms XuGap.WardDefect.outside_star
#print axioms XuGap.WardDefect.outside_square
#print axioms XuGap.WardDefect.outside_trace

end XuGap.WardDefect
