import XuGap.WardDefectEnergy
import XuGap.WardDefectPartial

/-!
# Defect in a graded intertwining relation

The imbalance costs a full null direction per unit. The two
involutions can be different and need no common eigenframe.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem trace_cross (B C : Matrix I I ℂ) :
    (B * Cᴴ).trace.re = (C * Bᴴ).trace.re := by
  have he := congrArg Complex.re (Matrix.trace_conjTranspose (B*Cᴴ))
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Complex.star_def,Complex.conj_re] at he
  exact he.symm

theorem trace_one_side (U E : Matrix I I ℂ) (hu : Uᴴ * U = 1)
    (he : Eᴴ = E) (hs : E * E = E) : (U*E).trace.re ≤ E.trace.re := by
  have h := energy_nn (U*E-E)
  have h1 : U * E * Eᴴ = U*E := by rw [he,Matrix.mul_assoc,hs]
  have h2 : energy (U * E) = E.trace.re := by
    rw [energy_gram,hu,Matrix.mul_one,he,hs]
  rw [energy] at h2
  rw [energy,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,trace_cross E (U*E),h2,h1,he,hs] at h
  linarith

theorem trace_projected (U E : Matrix I I ℂ) (hu : Uᴴ * U = 1)
    (he : Eᴴ = E) (hs : E * E = E) : |(U*E).trace.re| ≤ E.trace.re := by
  have hn : (-U)ᴴ * (-U) = 1 := by rw [Matrix.conjTranspose_neg,neg_mul_neg,hu]
  have h := trace_one_side (-U) E hn he hs
  rw [neg_mul,Matrix.trace_neg,Complex.neg_re,neg_le] at h
  exact abs_le.mpr ⟨h,trace_one_side U E hu he hs⟩

variable [Nonempty I] (A L R : Matrix I I ℂ)

theorem trace_split (h : L*A = -(A*R)) :
    L.trace + R.trace = (L * outside A).trace + (R * nullSpace A).trace := by
  have h1 : nullSpace A = 1 - green A * A := by rw [green_right,sub_sub_cancel]
  rw [outside,h1,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,
    ← Matrix.mul_assoc L,h,Matrix.neg_mul,Matrix.trace_sub,Matrix.trace_neg,
    Matrix.trace_sub,← Matrix.mul_assoc R,Matrix.trace_mul_cycle R,
    Matrix.mul_assoc A]
  abel

theorem imbalance (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) (h : L*A = -(A*R)) :
    |(L.trace + R.trace).re| ≤ 2 * missing A := by
  have h1 := trace_projected L _ hl (outside_star A) (outside_square A)
  have h2 := trace_projected R _ hr (null_star A) (null_square A)
  rw [outside_trace,Complex.natCast_re] at h1
  rw [null_trace,Complex.natCast_re] at h2
  rw [trace_split A L R h,Complex.add_re,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

#print axioms XuGap.WardDefect.trace_cross
#print axioms XuGap.WardDefect.trace_one_side
#print axioms XuGap.WardDefect.trace_projected
#print axioms XuGap.WardDefect.trace_split
#print axioms XuGap.WardDefect.imbalance

end XuGap.WardDefect
