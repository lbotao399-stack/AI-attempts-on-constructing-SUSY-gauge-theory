import XuGap.WardDefectVacuum
import XuGap.WardGramWeight
import XuGap.SeaLaw

/-!
# Index observables of the original positive sea

We integrate the undivided bound first. A continuous representative
of the index is needed only on the nonzero gauge collar.
-/

noncomputable section
open scoped Matrix ENNReal
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.Measured.Sea
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def chargeValue (U : r.gaugeConfig) : ℝ :=
  (Matrix.trace ((1/2:ℂ) • (chir - polarityExtension (wilsonH U)))).re

theorem charge_cont : Continuous (chargeValue r) := by
  have h : Continuous (fun U : r.gaugeConfig =>
      (1/2:ℂ) • (chir - polarityExtension (wilsonH U))) :=
    continuous_const.smul (continuous_const.sub (polarityExtension_continuous.comp wilsonH_continuous))
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp h)

theorem charge_agrees (U : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0) :
    chargeValue r U = (indexValue r U:ℝ) := by
  rw [chargeValue,polarityExtension_eq_actual r.beta U (actual_slack_admitted r.beta U hu),
    ← axialQ_formula,axial_index r U hu,Complex.intCast_re]

def law := probability r.geometry.n r.beta m

theorem integrable_charge (hm : 0 < m) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun U => f (indexValue r U)) (law r m) := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  have h := (hf.comp (charge_cont r)).integrable_of_hasCompactSupport
    (μ := law r m) (HasCompactSupport.of_compactSpace _)
  refine h.congr ?_
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  exact congrArg f (charge_agrees r U hu)

theorem marginal_real (hm : 0 < m) (g : r.gaugeConfig → ℝ) :
    (∫ U, g U ∂law r m) =
      (∫ U, density r.beta m U * g U ∂linkMeasure r.geometry.n) /
        total r.geometry.n r.beta m := by
  rw [law,probability,integral_withDensity_eq_integral_toReal_smul
    (weight_cont r.beta m r.geometry.even).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_sign _ _ r.geometry.even hm _),smul_eq_mul,
    weightAt,div_mul_eq_mul_div]

#print axioms XuGap.WardDefect.chargeValue
#print axioms XuGap.WardDefect.charge_cont
#print axioms XuGap.WardDefect.charge_agrees
#print axioms XuGap.WardDefect.law
#print axioms XuGap.WardDefect.integrable_charge
#print axioms XuGap.WardDefect.marginal_real

end XuGap.WardDefect
