import XuGap.WardDeflatedSum

/-!
# Use the same singular frame for the determinant and its response
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

def line (x : I → ℝ) (t : ℝ) : I → ℝ := 1 + t • x

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem line_pos (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    0 < line x t i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hx i))

omit [Nonempty I] in
theorem det_spec (v : I → ℝ) : (spec (frame A) v).det = (∏ i, v i : ℝ) := by
  have h := congrArg Matrix.det (frame_unit A)
  rw [Matrix.det_mul,Matrix.det_one] at h
  change (frame A * Matrix.diagonal (fun i => (v i:ℂ)) * (frame A)ᴴ).det = _
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Complex.ofReal_prod]
  rw [mul_comm,← mul_assoc,h,one_mul]

omit [Nonempty I] in
theorem trace_spec (v : I → ℝ) : (spec (frame A) v).trace = (∑ i, v i : ℝ) := by
  change (frame A * Matrix.diagonal (fun i => (v i:ℂ)) * (frame A)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle,frame_unit,Matrix.one_mul,Matrix.trace_diagonal,Complex.ofReal_sum]

theorem shifted_spec (t : ℝ) : shifted A t = spec (frame A) (line (levels A) t) := by
  rw [line,spec_add,spec_one _ (frame_onto A),spec_smul,shifted,spectral]
  rfl

theorem shifted_det (t : ℝ) :
    (shifted A t).det = (∏ i, line (levels A) t i : ℝ) := by
  rw [shifted_spec,det_spec]

theorem shifted_unit {t : ℝ} (ht : 0 ≤ t) : IsUnit (shifted A t).det := by
  rw [shifted_det,isUnit_iff_ne_zero,Complex.ofReal_ne_zero]
  exact (Finset.prod_pos fun i _ => line_pos _ (levels_nonneg A) ht i).ne'

#print axioms XuGap.WardDeflated.line
#print axioms XuGap.WardDeflated.line_pos
#print axioms XuGap.WardDeflated.det_spec
#print axioms XuGap.WardDeflated.trace_spec
#print axioms XuGap.WardDeflated.shifted_spec
#print axioms XuGap.WardDeflated.shifted_det
#print axioms XuGap.WardDeflated.shifted_unit

end XuGap.WardDeflated
