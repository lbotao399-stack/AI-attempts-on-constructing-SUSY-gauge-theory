import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! Isolated literal scalar in ActualCompatibleSmoothClip432. No physical
group, row, window or chronological source import. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo.ScalarFTC
open MeasureTheory Set

/-- This is definitionally the very same interval integral as
HardTwo.actualClipAsinFactor, with a separate name to avoid redeclaration. -/
def actualClipAsinFactorScalar (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (Real.sqrt (1 - s*t^2))⁻¹

/-- The removable scalar identity, including r=0 without division by sin. -/
theorem actualClipAsinFactorScalar_sin_mul (r : ℝ) (hr : 0 ≤ r)
    (hcap : r < Real.pi / 2) :
    actualClipAsinFactorScalar (Real.sin r ^ 2) * Real.sin r = r := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hrlo : -(Real.pi / 2) < r := by linarith
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨hrlo,hcap⟩
  have hs0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr (by linarith)
  have hs1 : Real.sin r < 1 := by
    apply lt_of_le_of_ne (Real.sin_le_one r)
    intro h
    have hsq := Real.sin_sq_add_cos_sq r
    rw [h] at hsq
    nlinarith [sq_pos_of_pos hc]
  let f : ℝ → ℝ := fun t => Real.arcsin (Real.sin r * t)
  let k : ℝ → ℝ := fun t => Real.sin r * (Real.sqrt (1 - Real.sin r ^ 2 * t ^ 2))⁻¹
  have hst (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      0 ≤ Real.sin r*t ∧ Real.sin r*t < 1 := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact ⟨mul_nonneg hs0 ht.1, (mul_le_of_le_one_right hs0 ht.2).trans_lt hs1⟩
  have hpos (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      0 < 1 - Real.sin r^2*t^2 := by
    have hx := hst t ht
    nlinarith [mul_pos (sub_pos.mpr hx.2)
      (show 0 < 1 + Real.sin r*t by linarith [hx.1])]
  have hk0 : Continuous (fun t : ℝ => Real.sqrt (1 - Real.sin r^2*t^2)) :=
    Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  have hk1 : ContinuousOn (fun t : ℝ => (Real.sqrt (1 - Real.sin r^2*t^2))⁻¹)
      (uIcc (0:ℝ) 1) :=
    hk0.continuousOn.inv₀ (fun t ht => (Real.sqrt_pos.2 (hpos t ht)).ne')
  have hk : ContinuousOn k (uIcc (0:ℝ) 1) := continuousOn_const.mul hk1
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt f (k t) t := by
    have hx := hst t ht
    have hleft : Real.sin r*t ≠ -1 := by linarith [hx.1]
    have hright : Real.sin r*t ≠ 1 := ne_of_lt hx.2
    have hlin : HasDerivAt (fun q : ℝ => Real.sin r*q) (Real.sin r) t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (Real.sin r)
    have h := (Real.hasDerivAt_arcsin hleft hright).comp t hlin
    change HasDerivAt (fun q : ℝ => Real.arcsin (Real.sin r * q)) _ t at h
    simpa only [f,k,one_div,mul_pow,mul_comm] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hk.intervalIntegrable
  have hfi : f 1 - f 0 = r := by
    simp only [f,mul_one,mul_zero,Real.arcsin_zero,sub_zero,
      Real.arcsin_sin (le_of_lt hrlo) (le_of_lt hcap)]
  rw [hfi] at hFTC
  change (∫t in (0:ℝ)..1, Real.sin r *
    (Real.sqrt (1 - Real.sin r ^ 2*t^2))⁻¹) = r at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  exact (mul_comm _ _).trans hFTC

/-- The named quotient used by actualSmoothClipMatrix_eq on a nonzero
positive-angle compact chart. -/
theorem actualClipAsinFactorScalar_sin_sq (r : ℝ) (hr : 0 < r)
    (hcap : r < Real.pi / 2) :
    actualClipAsinFactorScalar (Real.sin r ^ 2) = r / Real.sin r := by
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr
    (by linarith [Real.pi_pos])
  exact (eq_div_iff hs.ne').2 (actualClipAsinFactorScalar_sin_mul r hr.le hcap)

/-- At the identity even the scalar itself takes its removable value. -/
theorem actualClipAsinFactorScalar_zero : actualClipAsinFactorScalar 0 = 1 := by
  simp [actualClipAsinFactorScalar]

end Step17Source.Occupied.HardTwo.ScalarFTC
