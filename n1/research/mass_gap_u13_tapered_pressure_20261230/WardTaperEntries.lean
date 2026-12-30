import XuGap.WardTaperAmplitude

/-!
# Exact cost in unscaled entries, including the cutoff trace
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {a h : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem slope_sq (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (i : I) :
    slope a h i ^ 2 = (1-a i)/h i := by
  rw [slope, div_pow,width_sq ha hh,sq,
    mul_div_mul_left _ _ (sub_pos.mpr (ha i)).ne']

theorem relative_energy (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (X : Matrix I I ℂ) :
    energy (relative a h X) =
      ∑ i, ∑ j, ((1-a i)/h i) * ‖X i j‖^2 * ((1-a j)/h j) := by
  rw [energy_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [relative, left, diag, Matrix.mul_diagonal, Matrix.diagonal_mul,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,slope_sq ha hh]

theorem relative_trace (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (X : Matrix I I ℂ) :
    (relative a h X * diag h).trace = (rem a * X).trace := by
  have hk : left a h * diag h = scale a h := by
    rw [← right_scale ha hh,← Matrix.mul_assoc,left_right ha hh,Matrix.one_mul]
  rw [relative,Matrix.mul_assoc,hk,Matrix.trace_mul_cycle,scale_left ha hh]

theorem linear_quadratic (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i)
    (h1 : ∀ i, h i ≤ 1) (X : Matrix I I ℂ) :
    expense (relative a h X) (diag h) ≤ 2 * (rem a * X).trace.re +
      2 * energy (relative a h X) := by
  rw [expense_eq,relative_trace ha hh]
  have he := right_energy (relative a h X) (h := h)
    (fun i => by rw [abs_of_pos (hh i)]; exact h1 i)
  linarith only [he]

#print axioms XuGap.WardTaper.slope_sq
#print axioms XuGap.WardTaper.relative_energy
#print axioms XuGap.WardTaper.relative_trace
#print axioms XuGap.WardTaper.linear_quadratic

end XuGap.WardTaper
