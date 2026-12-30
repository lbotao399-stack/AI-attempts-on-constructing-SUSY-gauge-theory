import XuGap.WardTaperTrace

/-!
# Weighted Hilbert--Schmidt energy with physical slot multiplicities
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

def diag (a : I → ℝ) : Matrix I I ℂ := Matrix.diagonal (fun i => (a i:ℂ))

omit [Fintype I] in
theorem diag_star (a : I → ℝ) : (diag a)ᴴ = diag a := by
  simp [diag,Complex.star_def]

theorem diag_mul (a b : I → ℝ) :
    diag a * diag b = diag (fun i => a i * b i) := by
  simp [diag,Matrix.diagonal_mul_diagonal]

theorem diag_unit {a : I → ℝ} (ha : ∀ i, 0 < a i) : IsUnit (diag a).det := by
  rw [diag,Matrix.det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (ha i).ne')

theorem diag_energy (h : I → ℝ) : energy (diag h) = ∑ i, h i ^ 2 := by
  rw [energy,diag_star,diag_mul,diag,Matrix.trace_diagonal,Complex.re_sum]
  simp [pow_two]

theorem right_energy (Y : Matrix I I ℂ) {h : I → ℝ} (hh : ∀ i, |h i| ≤ 1) :
    energy (Y * diag h) ≤ energy Y := by
  rw [energy_eq,energy_eq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [diag, Matrix.mul_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hh j)) _

#print axioms XuGap.WardTaper.diag
#print axioms XuGap.WardTaper.diag_star
#print axioms XuGap.WardTaper.diag_mul
#print axioms XuGap.WardTaper.diag_unit
#print axioms XuGap.WardTaper.diag_energy
#print axioms XuGap.WardTaper.right_energy

end XuGap.WardTaper
