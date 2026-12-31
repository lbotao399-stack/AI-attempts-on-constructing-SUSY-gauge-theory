import Mathlib

/-!
# The two-color coefficient of the linear fluctuation, Xu §5

The scalar argument is the real transfer along the displacement. Only
the unit-separation multiplier is inverted. A linear map on the transfer
patch includes the direction and any rescaling of the patch.
-/

noncomputable section

open Set

open scoped ContDiff ENat

namespace XuGap

def rootFactor (v : ℂ) (t : ℝ) : ℂ :=
  v * (Complex.exp ((↑(t/2) : ℂ) * Complex.I) +
    Complex.exp (-(↑(t/2) : ℂ) * Complex.I))

theorem root_cos (v : ℂ) (t : ℝ) :
    rootFactor v t = 2 * v * (Real.cos (t/2) : ℂ) := by
  rw [Complex.ofReal_cos]
  unfold rootFactor Complex.cos
  ring

theorem root_lower (v : ℂ) {t : ℝ} (ht : |t| ≤ 1) :
    7/4 * ‖v‖ ≤ ‖rootFactor v t‖ := by
  have h : 7/8 ≤ Real.cos (t/2) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have hs := (abs_le.mp ht)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]
  rw [root_cos, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ Real.cos (t/2))]
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg v)]

theorem root_inverse {v : ℂ} (hv : v ≠ 0) {t : ℝ} (ht : |t| ≤ 1) :
    rootFactor v t ≠ 0 ∧ (rootFactor v t)⁻¹ * rootFactor v t = 1 ∧
      ‖(rootFactor v t)⁻¹‖ ≤ (7/4 * ‖v‖)⁻¹ := by
  have hp : 0 < 7/4 * ‖v‖ := by positivity
  have h := root_lower v ht
  have hn := norm_pos_iff.mp (hp.trans_le h)
  refine ⟨hn,inv_mul_cancel₀ hn,?_⟩
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hp h

theorem root_smooth {v : ℂ} (hv : v ≠ 0) {t : ℝ} (ht : |t| ≤ 1) :
    ContDiffAt ℝ ∞ (fun s => (rootFactor v s)⁻¹) t := by
  refine ContDiffAt.inv (f := rootFactor v) ?_ (root_inverse hv ht).1
  rw [show rootFactor v = (fun s => 2 * v * (Real.cos (s/2) : ℂ)) from funext (root_cos v)]
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t
    ((contDiffAt_id.div_const (2:ℝ)).cos))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end XuGap
