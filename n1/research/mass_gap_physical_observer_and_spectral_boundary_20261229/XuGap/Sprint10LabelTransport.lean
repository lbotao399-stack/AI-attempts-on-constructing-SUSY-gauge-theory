import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Stationary transport for a moving [0,1] mask. Total signed mass is
conserved after integration. Absolute variation must still be taken
label by label. The one-sided bound has the sharp factor 1/2.
-/

noncomputable section
namespace XuGap.Sprint10
open MeasureTheory Set Finset
variable {ι Ω : Type*} [MeasurableSpace Ω]

theorem masked_change (s : Finset ι) (m d : ι → ℝ) (hm : ∀ j ∈ s, m j ∈ Icc (0 : ℝ) 1) :
    2 * (∑ j ∈ s, m j * d j) ≤ (∑ j ∈ s, |d j|) + ∑ j ∈ s, d j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases le_total 0 (d j) with h | h
  · rw [abs_of_nonneg h]
    linarith [mul_le_of_le_one_left h (hm j hj).2]
  · rw [abs_of_nonpos h]
    linarith [mul_nonpos_of_nonneg_of_nonpos (hm j hj).1 h]

/-- d is the vector of weight differences between endpoints, evaluated
against the same terminal mask on both terms. -/
theorem stationary_mask (μ : Measure Ω) (s : Finset ι) (m d : Ω → ι → ℝ)
    (hm : ∀ x, ∀ j ∈ s, m x j ∈ Icc (0 : ℝ) 1)
    (hmd : Integrable (fun x => ∑ j ∈ s, m x j * d x j) μ)
    (hv : Integrable (fun x => ∑ j ∈ s, |d x j|) μ)
    (hd : Integrable (fun x => ∑ j ∈ s, d x j) μ)
    (hz : (∫ x, ∑ j ∈ s, d x j ∂μ) = 0) :
    2 * (∫ x, ∑ j ∈ s, m x j * d x j ∂μ) ≤ ∫ x, ∑ j ∈ s, |d x j| ∂μ := by
  have h := integral_mono (hmd.const_mul 2) (hv.add hd) (fun x => masked_change s _ _ (hm x))
  simp only [Pi.add_apply, integral_const_mul, integral_add hv hd, hz, add_zero] at h
  exact h

/-- F is the frozen-weight mask average at plus and minus t.
The pointwise error bound follows by stationary_mask and labelwise AC. -/
theorem quarter_transport (F : ℝ → ℝ) (T D L M B ρ : ℝ) (ht : 0 < T)
    (hf : IntervalIntegrable F volume 0 T)
    (he : ∀ t ∈ Icc (0 : ℝ) T, L ≤ F t + t * (D / 2))
    (hc : (∫ t in (0 : ℝ)..T, F t) ≤ T * (ρ * (M - B) + B)) :
    L ≤ ρ * M + (1 - ρ) * B + T / 4 * D := by
  have hi : IntervalIntegrable (fun t : ℝ => t * (D / 2)) volume 0 T :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hb := intervalIntegral.integral_mono_on ht.le
    (intervalIntegrable_const (c := L)) (hf.add hi) he
  simp only [Pi.add_apply, intervalIntegral.integral_add hf hi, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_mul_const, integral_id, sub_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- Two equal and opposite increments attain the coefficient and defeat
any multiple of the absolute change of total mass. -/
theorem two_label_exchange (u : ℝ) (hu : 0 < u) :
    2 * (1 * u + 0 * (-u)) = |u| + |-u| ∧ |u + -u| < |1 * u + 0 * (-u)| := by
  simp [abs_of_pos hu, hu, two_mul]

end XuGap.Sprint10
#print axioms XuGap.Sprint10.masked_change
#print axioms XuGap.Sprint10.stationary_mask
#print axioms XuGap.Sprint10.quarter_transport
#print axioms XuGap.Sprint10.two_label_exchange
