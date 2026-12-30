import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Set MeasureTheory Filter
open scoped Topology
set_option linter.unusedSectionVars false
namespace DotD12Average

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

noncomputable def localLaw (μ : Measure X) (s : Set X) : Measure X :=
  (μ s)⁻¹ • μ.restrict s

theorem localLaw_prob (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hp : 0 < μ s) : IsProbabilityMeasure (localLaw μ s) := by
  refine ⟨?_⟩
  change (μ s)⁻¹ * (μ.restrict s Set.univ) = 1
  rw [Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt hp) (measure_ne_top μ s)

theorem localLaw_ae (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ y ∂localLaw μ s, y ∈ s :=
  Measure.ae_smul_measure (ae_restrict_mem hs) _

/-- Actual normalized local vector expectation has error bounded by the
oscillation on its support. -/
theorem probability_error (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} {v : ℂ} {ε : ℝ} (hf : Integrable f ν)
    (h : ∀ᵐ y ∂ν, ‖f y - v‖ ≤ ε) :
    ‖(∫ y, f y ∂ν) - v‖ ≤ ε := by
  have hconst : (∫ _ : X, v ∂ν) = v := by simp
  have hsub := integral_sub hf (integrable_const v)
  rw [← hconst, ← hsub]
  simpa using norm_integral_le_of_norm_le_const h

/-- Source-bound averaging step: for the normalized restrictions of the
original measure to positive sets shrinking inside the good compact set,
the local observable expectation tends to its value at the selected point.
No global continuity or uniformity over an increasing word family. -/
theorem local_average_tendsto (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (x : X) (f : X → ℂ) (s : ℕ → Set X)
    (hc : ContinuousWithinAt f S x)
    (hmeas : ∀ n, MeasurableSet (s n))
    (hpos : ∀ n, 0 < μ (s n))
    (hint : ∀ n, Integrable f (localLaw μ (s n)))
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, s n ⊆ S ∩ Metric.ball x δ) :
    Tendsto (fun n ↦ ∫ y, f y ∂localLaw μ (s n)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 hc (ε/2) (half_pos hε)
  filter_upwards [hsmall δ hδ] with n hn
  let ν := localLaw μ (s n)
  letI : IsProbabilityMeasure ν := localLaw_prob μ (hpos n)
  have hnorm : ∀ᵐ y ∂ν, ‖f y - f x‖ ≤ ε/2 :=
    (localLaw_ae μ (hmeas n)).mono fun y hy => by
      have hy' := hn hy
      have hlt := hδf hy'.1 hy'.2
      exact le_of_lt (by simpa [dist_eq_norm] using hlt)
  have h := probability_error ν (hint n) hnorm
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h (half_lt_self hε)

end DotD12Average

#print axioms DotD12Average.localLaw_prob
#print axioms DotD12Average.localLaw_ae
#print axioms DotD12Average.probability_error
#print axioms DotD12Average.local_average_tendsto
