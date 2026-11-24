-- SPDX-License-Identifier: Apache-2.0
import SU2Dimension
import YM.TraceExtension.Wick.Refute

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Next.Foundations Filter Set MeasureTheory Mink Boundary TraceExtension
open scoped Topology

variable {C : Family SUtwo} {o : Extraction.Order} {S : Table C.book}
    {F : Spec.Final C o S} {μ : Measure E4}

/-- The cone density for the spectrum of the same centered trace. -/
theorem su2_trace_spectrum
    (hm : TraceSpectrum F μ)
    (ht : EuclideanAsymptotic F (3 * (SUtwo.lieDim : ℝ) / Real.pi ^ 4))
    (φ : Probe E4) :
    Tendsto (fun r : ℝ => Zlog r • ∫ p, φ (r⁻¹ • p) ∂μ)
      atTop (𝓝 ((3 / (512 * Real.pi ^ 5) : ℝ) • ∫ p in cone, m p ^ 2 • φ p)) := by
  rw [su2_trace_color_factor] at ht
  have hcoef : (9 / Real.pi ^ 4) / (1536 * Real.pi) = 3 / (512 * Real.pi ^ 5) := by
    field_simp [Real.pi_ne_zero]
    ring
  simpa only [hcoef] using spectral_limit (by positivity) hm ht φ

/-- The trace on this witness is excluded from each submitted finite Wick list. -/
theorem su2_trace_excludes_wick
    (ht : EuclideanAsymptotic F (3 * (SUtwo.lieDim : ℝ) / Real.pi ^ 4))
    (terms : Wick.Collection) :
    ¬ euclidean F =ᶠ[Wick.past] Wick.atPoint terms := by
  rw [su2_trace_color_factor] at ht
  exact Wick.euclidean_excludes ht (by positivity) terms

end YM.OctoberReview

#print axioms YM.OctoberReview.su2_trace_spectrum
#print axioms YM.OctoberReview.su2_trace_excludes_wick
