import XuGap.WardTaperFactors

/-!
# Vacuum comparison for nonuniform masses and arbitrary contact sets
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

def amplitude (a : I → ℝ) (O : Matrix I I ℂ) := Real.sqrt ‖(base (rem a) O).det‖

variable {a h : I → ℝ} {O O' : Matrix I I ℂ}

theorem amplitude_nn (a : I → ℝ) (O : Matrix I I ℂ) : 0 ≤ amplitude a O :=
  Real.sqrt_nonneg _

theorem amplitude_sq (a : I → ℝ) (O : Matrix I I ℂ) :
    amplitude a O ^ 2 = ‖(base (rem a) O).det‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem advance_pos (ho : circle O) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) : 0 < amplitude (advance a h) O := by
  apply Real.sqrt_pos.mpr
  rw [rem_advance a1 hh]
  exact norm_pos_iff.mpr (raised_unit ho (diag_star _) (remainder a0)
    (diag_unit (width_pos a1 hh))).ne_zero

theorem signed (ho : circle O) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) :
    amplitude a O' ≤ Real.exp (expense (relative a h (O-O')) (diag h) / 4) *
      amplitude (advance a h) O := by
  apply positive_pf (amplitude_nn _ _)
  rw [amplitude_sq,amplitude_sq,rem_advance a1 hh]
  exact local_det ho (diag_star _) (remainder a0) (diag_unit (width_pos a1 hh))
    (right_rem a1) (right_scale a1 hh) (factor a1 hh _)

theorem unsigned (ho : circle O) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) :
    amplitude a O' ≤ Real.exp (((∑ i, h i^2) + 3 * energy (relative a h (O-O'))) / 4) *
      amplitude (advance a h) O := by
  have hq := quadratic (relative a h (O-O')) (diag h)
    (right_energy _ (fun i => by rw [abs_of_pos (hh i)]; exact h1 i))
  rw [diag_energy] at hq
  exact (signed ho a0 a1 hh).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hq (by norm_num))) (amplitude_nn _ _))

#print axioms XuGap.WardTaper.amplitude
#print axioms XuGap.WardTaper.amplitude_nn
#print axioms XuGap.WardTaper.amplitude_sq
#print axioms XuGap.WardTaper.advance_pos
#print axioms XuGap.WardTaper.signed
#print axioms XuGap.WardTaper.unsigned

end XuGap.WardTaper
