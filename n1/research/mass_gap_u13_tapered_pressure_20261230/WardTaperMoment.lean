import XuGap.WardTaperProbability

/-!
# Integrability and the normalized exponential moment under a density comparison
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ}
  {a h : Slot n → ℝ} {T : Config n → Config n}
  {f D P : Config n → ℝ} {L : ℝ}

theorem moment_bound (e : Even n) (a0 : ∀ i, 0 ≤ a i)
    (hm : Measurable f) (hi : Integrable (fun U => density β (advance a h) (T U)) (linkMeasure n))
    (hc : ∀ U, Real.exp (f U) * density β a U ≤ density β (advance a h) (T U))
    (hv : ∫ U, density β (advance a h) (T U) ∂linkMeasure n ≤ L * total β (advance a h)) :
    Integrable (fun U => Real.exp (f U)) (law β a) ∧
      ∫ U, Real.exp (f U) ∂law β a ≤ L * total β (advance a h) / total β a := by
  have ht := total_pos β e a0
  have hd := ((density_cont β a).measurable.div_const (total β a)).ennreal_ofReal
  have hl : ∀ᵐ U ∂linkMeasure n, ENNReal.ofReal (density β a U / total β a) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hr (U : Config n) : (ENNReal.ofReal (density β a U / total β a)).toReal =
      density β a U / total β a :=
    ENNReal.toReal_ofReal (div_nonneg (density_nn _ _ _) ht.le)
  have hg : Integrable (fun U => Real.exp (f U) * density β a U) (linkMeasure n) := by
    refine hi.mono' (((Real.measurable_exp.comp hm).mul
      (density_cont β a).measurable).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
    intro U
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (density_nn _ _ _))]
    exact hc U
  constructor
  · rw [law,integrable_withDensity_iff hd hl]
    simp only [hr, ← mul_div_assoc]
    exact hg.div_const _
  · rw [law,integral_withDensity_eq_integral_toReal_smul hd hl]
    simp only [hr, smul_eq_mul, div_mul_eq_mul_div, mul_comm (density β a _), integral_div]
    exact div_le_div_of_nonneg_right ((integral_mono hg hi hc).trans hv) ht.le

#print axioms XuGap.WardTaper.moment_bound

end XuGap.WardTaper
