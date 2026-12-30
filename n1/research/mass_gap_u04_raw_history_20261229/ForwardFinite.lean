import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From a finite table to its law, with the original order of scalar factors
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def table (w : I → ℝ) : Measure I :=
  Measure.count.withDensity (fun i => ENNReal.ofReal (w i))

theorem table_probability (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    IsProbabilityMeasure (table w) := by
  constructor
  rw [table,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_count,
    tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]

theorem table_integral (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (F : I → ℂ) :
    (∫ i, F i ∂table w) = ∑ i, F i * (w i : ℂ) := by
  rw [table,integral_withDensity_eq_integral_toReal_smul
    (measurable_of_countable _) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_count]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_ofReal (hw i),Complex.real_smul,mul_comm]

theorem bounded_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {F : X → ℂ} {M : ℝ} (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ M) :
    Integrable F μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

#print axioms XuGap.Forward.table
#print axioms XuGap.Forward.table_probability
#print axioms XuGap.Forward.table_integral
#print axioms XuGap.Forward.bounded_integral

end XuGap.Forward
