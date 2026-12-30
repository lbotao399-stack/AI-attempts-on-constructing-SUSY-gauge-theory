import XuGap.WardDefectNull

/-!
# Scaling the kernel, with exact power equal to its dimension
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open XuGap.WardGram XuGap.ActualU1PolaritySpectralU01
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℂ)

omit [Nonempty I] in
theorem null_trace : (nullSpace A).trace = (missing A:ℂ) := by
  change (frame A * Matrix.diagonal (fun i => (excluded A i:ℂ)) * (frame A)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle,frame_unit,Matrix.one_mul,Matrix.trace_diagonal,missing_count]
  simp only [excluded,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    Finset.sum_boole]

def shrink (E : Matrix I I ℂ) (t : ℝ) := 1-E+(t:ℂ) • E

theorem shrink_spec (t : ℝ) : shrink (nullSpace A) t =
    spec (frame A) (fun i => if levels A i = 0 then t else 1) := by
  rw [shrink,nullSpace,← spec_one _ (frame_onto A),← spec_sub,← spec_smul,← spec_add]
  apply congrArg (spec (frame A))
  funext i
  by_cases h : levels A i = 0 <;> simp [h,excluded]

theorem shrink_det {t : ℝ} (ht : 0 ≤ t) :
    ‖(shrink (nullSpace A) t).det‖ = t ^ missing A := by
  rw [shrink_spec]
  change ‖(frame A * Matrix.diagonal (fun i => ((if levels A i = 0 then t else 1:ℝ):ℂ)) *
    (frame A)ᴴ).det‖ = _
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_diagonal,
    norm_mul,norm_mul,norm_star,frame_volume,mul_one,one_mul,norm_prod,missing_count]
  simp only [Complex.norm_real,Real.norm_eq_abs,apply_ite abs,abs_of_nonneg ht,abs_one]
  rw [Finset.prod_ite (fun _ => t) (fun _ => (1:ℝ)),Finset.prod_const,
    Finset.prod_const_one,mul_one]

#print axioms XuGap.WardDefect.null_trace
#print axioms XuGap.WardDefect.shrink
#print axioms XuGap.WardDefect.shrink_spec
#print axioms XuGap.WardDefect.shrink_det

end XuGap.WardDefect
