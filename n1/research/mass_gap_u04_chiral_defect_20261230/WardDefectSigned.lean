import XuGap.WardDefectSpin
import XuGap.WardDefectGrades

/-!
# Counting missing directions from the signed overlap index
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.WardGram
namespace XuGap.WardDefect

variable {n k : ℕ} (s : Fin k → ℤ)

def signs := Matrix.diagonal (fun i => (s i:ℂ))

theorem signs_unit (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (signs s)ᴴ * signs s = 1 := by
  rw [signs,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  have h : (fun i => star (fun j => (s j:ℂ)) i * (s i:ℂ)) = fun _ => (1:ℂ) := by
    funext i
    rcases hs i with he|he <;> simp [he]
  rw [h,Matrix.diagonal_one]

theorem signs_trace : (signs s).trace = ((∑ i, s i : ℤ):ℂ) := by
  rw [signs,Matrix.trace_diagonal,Int.cast_sum]

variable (f : Fin k → Slot n → ℂ) (hf : ∀ i, f i ᵥ* chir = (s i:ℂ) • f i)

include hf

theorem signs_left : Matrix.of f * chir = signs s * Matrix.of f := by
  ext i j
  rw [signs,Matrix.diagonal_mul,Matrix.mul_apply_eq_vecMul]
  exact congrFun (hf i) j

theorem signs_right : chir * (Matrix.of f)ᵀ = (Matrix.of f)ᵀ * signs s := by
  have h := congrArg Matrix.transpose (signs_left s f hf)
  rwa [Matrix.transpose_mul,grading_transpose,Matrix.transpose_mul,signs,
    Matrix.diagonal_transpose] at h

variable [NeZero n] (U : Config n) {β : ℝ} (hu : gaugeDensity β U ≠ 0) (m : ℝ)
include hu

theorem source_grade :
    (Matrix.of f * (massive U m - 1)) * opposite U =
      signs s * (Matrix.of f * (massive U m - 1)) := by
  rw [Matrix.mul_assoc,contact_pair U m hu,← Matrix.mul_assoc,signs_left s f hf,
    Matrix.mul_assoc]

theorem physical_missing (hs : ∀ i, s i = 1 ∨ s i = -1) :
    |((axialQ U).trace - ((∑ i, s i : ℤ):ℂ)).re| ≤
      missing (pad (charge * overlap U) (Matrix.of f * (massive U m - 1)) (Matrix.of f)) := by
  letI : Nonempty (Slot n) := inferInstance
  have h := grade_defect _ _ _ _ _ _ left_unit (right_unit U hu) (signs_unit s hs)
    (majorana_pair U hu) (source_grade s f hf U hu m) (signs_right s f hf)
  have e : (chir (n:=n)).trace - (signs s).trace + ((opposite U).trace - (signs s).trace) =
      (2:ℂ) * ((axialQ U).trace - ((∑ i, s i : ℤ):ℂ)) := by
    have hh := congrArg Matrix.trace (both_grades U)
    rw [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at hh
    rw [signs_trace,mul_sub,← hh]
    ring
  rw [e,two_mul,Complex.add_re,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0:ℝ)<2)

#print axioms XuGap.WardDefect.signs
#print axioms XuGap.WardDefect.signs_unit
#print axioms XuGap.WardDefect.signs_trace
#print axioms XuGap.WardDefect.signs_left
#print axioms XuGap.WardDefect.signs_right
#print axioms XuGap.WardDefect.source_grade
#print axioms XuGap.WardDefect.physical_missing

end XuGap.WardDefect
