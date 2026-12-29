import XuGap.WardIndexCut

/-!
# No boundary contribution from fixing an overlap index

Both the amplitude and its derivative vanish at every zero of the
nonnegative gauge density. No assertion about fixing the nullity is used.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured

theorem velocity_congr {Ω : Type} [TopologicalSpace Ω] (T : LinkFlow Ω) {x : Ω}
    {f g : Ω → ℂ} (he : f =ᶠ[𝓝 x] g) : velocity T f x = velocity T g x := by
  have ht : Tendsto (fun t => T.move t x) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,T.zero] using (T.path x).continuousAt (x := 0)
  exact Filter.EventuallyEq.deriv_eq (ht.eventually he)

variable (r : XuGap.ActualU1FiniteRegulator) (R : LinkRotation r.geometry.n)
    {f : r.gaugeConfig → ℂ} (ha : ∀ U, Along R.flow f U)
    (hz : ∀ U, gaugeDensity r.beta U = 0 → f U = 0)
    (hd : ∀ U, gaugeDensity r.beta U = 0 → velocity R.flow f U = 0)
    (j : ℤ)
include hz

include ha in
theorem class_along (U : r.gaugeConfig) :
    Along R.flow ((liveClass r j).indicator f) U := by
  by_cases hu : U ∈ traceClass r j
  · exact along_congr (ha U) (class_near r hz j U hu)
  · exact along_congr (along_const (0:ℂ)) (class_far r j U hu)

include hd in
theorem class_velocity :
    velocity R.flow ((liveClass r j).indicator f) =
      (liveClass r j).indicator (velocity R.flow f) := by
  funext U
  by_cases hu : U ∈ traceClass r j
  · rw [← velocity_congr R.flow (class_near r hz j U hu)]
    exact (class_near r hd j U hu).self_of_nhds
  · rw [← velocity_congr R.flow (class_far r j U hu)]
    rw [← (class_far r (f := velocity R.flow f) j U hu).self_of_nhds]
    exact (hasDerivAt_const (0:ℝ) (0:ℂ)).deriv

include ha hd in
theorem class_haar :
    (∫ U in liveClass r j, velocity R.flow f U ∂linkMeasure r.geometry.n) = 0 := by
  rw [← integral_indicator (live_measurable r j),← class_velocity r R hz hd j]
  exact along_haar R (class_along r R ha hz j)

#print axioms XuGap.Measured.velocity_congr
#print axioms XuGap.Measured.class_along
#print axioms XuGap.Measured.class_velocity
#print axioms XuGap.Measured.class_haar

end XuGap.Measured
