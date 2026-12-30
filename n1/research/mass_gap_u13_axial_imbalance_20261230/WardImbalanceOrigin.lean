import XuGap.WardImbalanceModulo

/-!
# Support at zero mass from the same determinant identity
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem occupied_index_zero (U : r.gaugeConfig)
    (hu : gaugeDensity r.beta U ≠ 0) (hv : vacuum U 0 ≠ 0) :
    indexValue r U = 0 := by
  have hinv := (vacuum_detects_unit r.beta U 0 r.geometry.even hu).mp hv
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hinv |>.ne_zero
  have h := (ratio_det r U hu 0 1).symm
  have h₀ := ratio_det r U hu 0 0
  simp only [Complex.ofReal_zero,zero_mul,one_mul,Complex.exp_zero] at h h₀
  have he : Complex.exp (indexValue r U:ℂ) = 1 :=
    mul_right_cancel₀ hd ((h.trans h₀).trans (one_mul _).symm)
  have h₁ : Real.exp (indexValue r U:ℝ) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp,Complex.ofReal_intCast,he,Complex.ofReal_one]
  exact_mod_cast (Real.exp_eq_one_iff _).mp h₁

theorem origin_ae : ∀ᵐ U ∂law r 0, indexValue r U = 0 := by
  rw [law,probability,ae_withDensity_iff
    (XuGap.Measured.Sea.weight_cont r.beta 0 r.geometry.even).measurable.ennreal_ofReal]
  apply Filter.Eventually.of_forall
  intro U h
  exact occupied_index_zero r U (fun hu => h (by simp [weightAt,density,hu]))
    (fun hv => h (by simp [weightAt,density,hv]))

theorem origin_score : (∫ U, loss (indexValue r U) ∂law r 0) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [origin_ae r] with U hu
  simp [loss,hu,wave_zero]

#print axioms XuGap.WardImbalance.occupied_index_zero
#print axioms XuGap.WardImbalance.origin_ae
#print axioms XuGap.WardImbalance.origin_score

end XuGap.WardImbalance
