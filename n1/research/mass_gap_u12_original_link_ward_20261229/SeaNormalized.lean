import XuGap.WardSeaWick
import XuGap.SeaLaw

/-!
# The original source integral with the physical orientation

A signed contraction polynomial has precisely the original left-source
normalization, including the sign as a function of the degree. Ordinary
continuous tests give genuine integrable readings, not just a formal
identity between totalized integrals.
-/

noncomputable section
open scoped Matrix BigOperators ENNReal
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (β m : ℝ) (e : Even n) (hm : 0 < m)

include e hm

theorem read_integrable (g F : Config n → ℂ)
    (h : ∀ U, gaugeDensity β U ≠ 0 → F U = vacuum U m * g U)
    (hf : Integrable (fun U => (gaugeDensity β U : ℂ) * F U) (linkMeasure n)) :
    Integrable g (probability n β m) := by
  rw [probability,integrable_withDensity_iff_integrable_smul'
    (weight_cont β m e).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply (hf.div_const (total n β m : ℂ)).congr
  refine Filter.Eventually.of_forall ?_
  intro U
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_sign β m e hm _),Complex.real_smul,weightAt,
    Complex.ofReal_div,density_cast β m e,div_mul_eq_mul_div]
  by_cases ha : gaugeDensity β U = 0
  · simp [ha]
  · rw [h U ha,mul_assoc]

variable (k : ℕ) (f : Config n → Fin k → Slot n → ℂ)

theorem wick_integrable (hf : Continuous f) :
    Integrable (fun U => pairs (uncut U m) (List.ofFn (f U))) (probability n β m) := by
  apply read_integrable β m e hm _ (fun U => leftSourceCoefficient U m k (f U))
    (fun U ha => wick_original U ha hm k (f U))
  have h := actual_weighted_word_integrable β m k f hf
    (fun U hu => actual_slack_admitted β U hu)
  simpa only [leftSourceCoefficient,mul_left_comm (gaugeDensity (n:=n) β _:ℂ) ((-1:ℂ)^(k*(k-1)/2))] using
    h.const_mul ((-1:ℂ)^(k*(k-1)/2))

theorem wick_integral :
    (∫ U, pairs (uncut U m) (List.ofFn (f U)) ∂probability n β m) =
      (-1:ℂ)^(k*(k-1)/2) * expectation β m k f := by
  rw [← source_average β m e hm _ (fun U => leftSourceCoefficient U m k (f U))
    (fun U ha => wick_original U ha hm k (f U))]
  unfold leftSourceCoefficient expectation numerator
  simp only [mul_left_comm (gaugeDensity (n:=n) β _:ℂ) ((-1:ℂ)^(k*(k-1)/2)),integral_const_mul,
    mul_div_assoc]

#print axioms XuGap.Measured.Sea.read_integrable
#print axioms XuGap.Measured.Sea.wick_integrable
#print axioms XuGap.Measured.Sea.wick_integral

end XuGap.Measured.Sea
