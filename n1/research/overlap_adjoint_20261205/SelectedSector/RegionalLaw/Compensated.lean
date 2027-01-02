import RegionalLaw.Mark

/-! At the actual fine input the regional excess removes the incoming square price identically. Use joint events measurable in both link arrays. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}
variable {d : ℕ} {A B H : ℝ}
variable (x : Run d P I O H A B)
    {r : ℝ} (hr : 0 ≤ r) (rh : r ≤ H)
    (event : Set (Config m)) (he : MeasurableSet event)
    {z : ℝ} (force : ∀ V ∈ event, z ≤ energy V O)
variable (F : Set (Config n × Config m)) (hF : MeasurableSet F)
    (excess : ∀ U V, (U,V) ∈ F → z + A * energy U I ≤ energy V O)

include x hr rh hF excess in
theorem section_bound (U : Config n) :
    (∫ V in (fun V => (U,V)) ⁻¹' F, P U V ∂linkMeasure m) ≤ Real.exp (r*(B-z)) := by
  have e := conditional P x hr rh ((fun V => (U,V)) ⁻¹' F)
    (hF.preimage (measurable_const.prodMk measurable_id))
    (z:=z+A*energy U I) (fun V hV => excess U V hV) U
  rwa [show B+A*energy U I-(z+A*energy U I)=B-z by ring] at e

include x hr rh hF excess in
theorem joint_bound {v : Config n → ℝ} (hv : Integrable v (linkMeasure n)) (hn : 0 ≤ v) :
    (∫ y in F, P y.1 y.2 * v y.1 ∂(linkMeasure n).prod (linkMeasure m)) ≤
      Real.exp (r*(B-z)) * ∫ U, v U ∂linkMeasure n := by
  haveI := BlockNoise.finite n
  haveI := BlockNoise.finite m
  let p := fun y : Config n × Config m => P y.1 y.2 * v y.1
  have hp : Integrable p ((linkMeasure n).prod (linkMeasure m)) :=
    BlockNoise.both P (BlockNoise.chain (estimate x).chain) v hv
  have h := hp.indicator hF
  rw [← integral_indicator hF,integral_prod _ h,← integral_const_mul]
  refine integral_mono h.integral_prod_left (hv.const_mul _) (fun U => ?_)
  let s := (fun V => (U,V)) ⁻¹' F
  have hs : MeasurableSet s := hF.preimage (measurable_const.prodMk measurable_id)
  have e : (fun V => F.indicator p (U,V)) = s.indicator (fun V => P U V * v U) := by
    funext V
    by_cases a : (U,V) ∈ F
    · exact (Set.indicator_of_mem a _).trans (Set.indicator_of_mem (show V ∈ s from a) (fun V => P U V * v U)).symm
    exact (Set.indicator_of_notMem a _).trans (Set.indicator_of_notMem (show V ∉ s from a) (fun V => P U V * v U)).symm
  change (∫ V, F.indicator p (U,V) ∂linkMeasure m) ≤ _
  rw [e,integral_indicator hs,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (section_bound P x hr rh F hF excess U) (hn U)

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.section_bound
#print axioms XuGap.RegionalLaw.joint_bound
