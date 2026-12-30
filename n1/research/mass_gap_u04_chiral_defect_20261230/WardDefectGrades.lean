import XuGap.WardDefectTrace
import XuGap.WardGramPad

/-!
# Two different chiral reflections on a single padded matrix
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J]
    (L R : Matrix J J ℂ) (S : Matrix I I ℂ)

def grade := Matrix.fromBlocks L (0 : Matrix J I ℂ) (0 : Matrix I J ℂ) (-S)

theorem grade_trace : (grade L S).trace = L.trace - S.trace := by
  have h : (grade L S).trace = L.trace + (-S).trace := by
    rw [Matrix.trace,Fintype.sum_sum_type]
    rfl
  rw [h,Matrix.trace_neg,sub_eq_add_neg]

variable [DecidableEq I] [DecidableEq J]

theorem grade_unit (h : Lᴴ * L = 1) (hs : Sᴴ * S = 1) :
    (grade L S)ᴴ * grade L S = 1 := by
  rw [grade,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.conjTranspose_zero,Matrix.conjTranspose_neg,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,h,neg_mul_neg,hs]

variable (A : Matrix J J ℂ) (X Y : Matrix I J ℂ)

omit [DecidableEq I] [DecidableEq J] in
theorem grade_pair (h : L*A = -(A*R)) (hx : X*R = S*X) (hy : L*Yᵀ = Yᵀ*S) :
    grade L S * pad A X Y = -(pad A X Y * grade R S) := by
  unfold grade pad
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,neg_zero,h,hx,hy]

variable [Nonempty J]

theorem grade_defect (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) (hs : Sᴴ * S = 1)
    (h : L*A = -(A*R)) (hx : X*R = S*X) (hy : L*Yᵀ = Yᵀ*S) :
    |(L.trace - S.trace + (R.trace - S.trace)).re| ≤ 2 * missing (pad A X Y) := by
  have he := imbalance _ _ _ (grade_unit L S hl hs) (grade_unit R S hr hs)
    (grade_pair L R S A X Y h hx hy)
  rwa [grade_trace,grade_trace] at he

#print axioms XuGap.WardDefect.grade
#print axioms XuGap.WardDefect.grade_trace
#print axioms XuGap.WardDefect.grade_unit
#print axioms XuGap.WardDefect.grade_pair
#print axioms XuGap.WardDefect.grade_defect

end XuGap.WardDefect
