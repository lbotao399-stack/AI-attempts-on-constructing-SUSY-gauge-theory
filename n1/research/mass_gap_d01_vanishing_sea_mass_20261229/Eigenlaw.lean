import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! Scalar identities on an arbitrary point of the overlap circle.
A height is its complex modulus. Real parts use the half normalization. -/

def shifted (z : ℂ) (m : ℝ) : ℂ := z + (m : ℂ) * (1 - z)

def centered (z : ℂ) (m : ℝ) : ℂ := (1 - z) / shifted z m

def heightSq (t m : ℝ) : ℝ := t + m^2 * (1 - t)

variable {z : ℂ} {t u m : ℝ}

lemma complement_normSq (hc : z.re = Complex.normSq z) :
    Complex.normSq (1 - z) = 1 - Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at hc ⊢
  nlinarith

theorem shifted_normSq (hc : z.re = Complex.normSq z) (m : ℝ) :
    Complex.normSq (shifted z m) = heightSq (Complex.normSq z) m := by
  simp only [shifted, heightSq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at hc ⊢
  linear_combination (2*m - 2*m^2) * hc

theorem centered_normSq (hc : z.re = Complex.normSq z) (m : ℝ) :
    Complex.normSq (centered z m) = (1 - Complex.normSq z) / heightSq (Complex.normSq z) m := by
  rw [centered, Complex.normSq_div, shifted_normSq hc, complement_normSq hc]

theorem centered_real (hc : z.re = Complex.normSq z) (m : ℝ) :
    (centered z m).re = m * Complex.normSq (centered z m) := by
  rw [centered, Complex.normSq_div, Complex.div_re, ← add_div, complement_normSq hc, ← mul_div_assoc]
  congr 1
  simp only [shifted, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at hc ⊢
  linear_combination (1 - 2*m) * hc

theorem height_floor (ht : 0 ≤ t) (hm : m^2 ≤ 1) :
    m^2 ≤ heightSq t m := by
  unfold heightSq
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hm)]

theorem height_strict (htu : t < u) (hm : m^2 < 1) :
    heightSq t m < heightSq u m := by
  unfold heightSq
  nlinarith [mul_pos (sub_pos.mpr htu) (sub_pos.mpr hm)]

lemma shifted_ne_zero (hc : z.re = Complex.normSq z) (hm : 0 < m) (hm' : m < 1) :
    shifted z m ≠ 0 := by
  intro h
  have hq := shifted_normSq hc m
  rw [h, Complex.normSq_zero] at hq
  have h' := height_floor (Complex.normSq_nonneg z) (m := m) (by nlinarith)
  nlinarith

theorem raw_contact (hc : z.re = Complex.normSq z) (hm : 0 < m) (hm' : m < 1) :
    (shifted z m)⁻¹ = 1 + (1 - (m : ℂ)) * centered z m := by
  rw [centered, ← mul_div_assoc, one_add_div (shifted_ne_zero hc hm hm')]
  rw [show shifted z m + (1 - (m : ℂ)) * (1 - z) = 1 by unfold shifted; ring, one_div]

theorem centered_floor (hc : z.re = Complex.normSq z) (hm : 0 < m) (hm' : m < 1) :
    m^2 * Complex.normSq (centered z m) ≤ 1 := by
  have ht := Complex.normSq_nonneg z
  have hp : 0 < heightSq (Complex.normSq z) m :=
    (sq_pos_of_pos hm).trans_le (height_floor ht (by nlinarith))
  rw [centered_normSq hc, ← mul_div_assoc, div_le_iff₀ hp, one_mul]
  unfold heightSq
  linarith

theorem kernel_exact (hm : 0 < m) :
    centered 0 m * (m : ℂ) = 1 := by
  simp [centered, shifted, hm.ne']

#print axioms Overlap.SeaMass.shifted
#print axioms Overlap.SeaMass.centered
#print axioms Overlap.SeaMass.heightSq
#print axioms Overlap.SeaMass.complement_normSq
#print axioms Overlap.SeaMass.shifted_normSq
#print axioms Overlap.SeaMass.centered_normSq
#print axioms Overlap.SeaMass.centered_real
#print axioms Overlap.SeaMass.height_floor
#print axioms Overlap.SeaMass.height_strict
#print axioms Overlap.SeaMass.shifted_ne_zero
#print axioms Overlap.SeaMass.raw_contact
#print axioms Overlap.SeaMass.centered_floor
#print axioms Overlap.SeaMass.kernel_exact

end Overlap.SeaMass
