import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# First moments from a paid chiral pair

This is Cauchy–Schwarz under a single probability. The constant-one
normalization is used when integrating the constant in the square.
-/

noncomputable section
open MeasureTheory
namespace XuGap.Measured.Sea

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (r : Ω → ℝ) {m : ℝ} (hm : 0 < m)

theorem mean_square (hr : AEStronglyMeasurable r μ)
    (hs : Integrable (fun z => (r z)^2) μ) :
    Integrable r μ ∧ (∫ z, r z ∂μ)^2 ≤ ∫ z, (r z)^2 ∂μ := by
  have ht : Integrable r μ := (hs.add (integrable_const 1)).mono' hr <|
    Filter.Eventually.of_forall fun z => by
      change ‖r z‖ ≤ (r z)^2 + 1
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (r z + 1)],by nlinarith [sq_nonneg (r z - 1)]⟩
  refine ⟨ht,?_⟩
  let a := ∫ z, r z ∂μ
  have h := integral_mono (ht.const_mul (2*a)) (hs.add (integrable_const (a^2)))
    (fun z => show 2*a*r z ≤ (r z)^2 + a^2 by nlinarith [sq_nonneg (r z-a)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hs (integrable_const (a^2)),integral_const] at h
  simp only [measureReal_univ_eq_one,one_smul] at h
  change a^2 ≤ _
  change 2*a*a ≤ _ + a^2 at h
  nlinarith only [h]

include hm

theorem weighted_mean (hr : AEStronglyMeasurable r μ)
    (hs : Integrable (fun z => m*(r z)^2) μ) :
    Integrable r μ ∧ (∫ z, r z ∂μ) ≤ √((∫ z, m*(r z)^2 ∂μ)/m) := by
  have h : Integrable (fun z => (r z)^2) μ := by
    simpa only [mul_div_cancel_left₀ _ hm.ne'] using hs.div_const m
  obtain ⟨hi,he⟩ := mean_square r hr h
  refine ⟨hi,?_⟩
  rw [integral_const_mul,mul_div_cancel_left₀ _ hm.ne']
  exact Real.le_sqrt_of_sq_le he

theorem propagated_mean (hr : AEStronglyMeasurable r μ)
    (hs : Integrable (fun z => m*(r z)^2) μ)
    (F : Ω → ℝ) (hf : AEStronglyMeasurable F μ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ᵐ z ∂μ, ‖F z‖ ≤ r z * B) :
    Integrable F μ ∧ (∫ z, F z ∂μ) ≤ B * √((∫ z, m*(r z)^2 ∂μ)/m) := by
  obtain ⟨hi,he⟩ := weighted_mean r hm hr hs
  have ht := hi.mul_const B
  have hI := ht.mono' hf h
  refine ⟨hI,?_⟩
  apply (integral_mono_ae hI ht (h.mono fun z hz => (le_abs_self _).trans hz)).trans
  rw [integral_mul_const,mul_comm]
  exact mul_le_mul_of_nonneg_left he hb

#print axioms XuGap.Measured.Sea.mean_square
#print axioms XuGap.Measured.Sea.weighted_mean
#print axioms XuGap.Measured.Sea.propagated_mean

end XuGap.Measured.Sea
