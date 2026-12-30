import TwistedVacuum.Paste

/-! Haar disintegration without a conditional probability kernel. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Set
variable {ι G : Type} [Fintype ι] [MeasurableSpace G] {ρ : Measure G} [IsProbabilityMeasure ρ]
variable [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]


omit [MeasurableSpace G] [Fintype ι] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem stitch_cont (p : ι → Prop) [DecidablePred p] :
    Continuous (fun z : (ι → G) × (ι → G) => stitch p z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases h : p i
  · simp only [stitch, if_pos h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [stitch, if_neg h]
    exact (continuous_apply _).comp continuous_snd

theorem stitch_integral (p : ι → Prop) [DecidablePred p] {F : (ι → G) → ℝ} (hc : Continuous F) :
    let m := Measure.pi (fun _ : ι => ρ)
    (∫ u, ∫ v, F (stitch p u v) ∂m ∂m) = ∫ z, F z ∂m := by
  let t := fun z : (ι → G) × (ι → G) => stitch p z.1 z.2
  let m := Measure.pi (fun _ : ι => ρ)
  have h : MeasurePreserving t (m.prod m) m := stitch_law p
  have hi : Integrable (fun z => F (t z)) (m.prod m) :=
    (hc.comp (stitch_cont p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ u, ∫ v, F (stitch p u v) ∂m ∂m) = ∫ z, F z ∂m
  calc
    _ = ∫ z, F (t z) ∂m.prod m := (integral_prod _ hi).symm
    _ = ∫ z, F z ∂(m.prod m).map t := (integral_map h.measurable.aemeasurable
      hc.measurable.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

#print axioms TwistedVacuum.stitch_cont
#print axioms TwistedVacuum.stitch_integral

end TwistedVacuum
end
