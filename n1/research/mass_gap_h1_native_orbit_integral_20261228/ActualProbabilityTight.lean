import Mathlib.MeasureTheory.Measure.Tight
import XuGap.ActualUltraLimitIntegral
noncomputable section
open MeasureTheory
namespace XuGap
theorem actual_probability_tight {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (δ : ℝ) (hd : 0 < δ) :
    ∃ K : Set E, IsCompact K ∧ μ.real Kᶜ ≤ δ := by
  have h := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=μ)) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hd)
  obtain ⟨K,hK,hμ⟩ := h
  refine ⟨K,hK,?_⟩
  have H := hμ μ (by simp)
  change (μ Kᶜ).toReal ≤ δ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal hd.le)
#print axioms XuGap.actual_probability_tight
end XuGap
