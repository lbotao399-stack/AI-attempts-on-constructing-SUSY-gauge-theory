import TwistedVacuum.Haar

/-! Reversing any links and permuting them preserves product Haar measure. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι]


theorem invHaar : MeasurePreserving (fun u : SU2 => u⁻¹) gaugeHaar gaugeHaar := by
  haveI := rightHaar
  refine ⟨measurable_inv, ?_⟩
  change gaugeHaar.inv = gaugeHaar
  haveI : IsProbabilityMeasure gaugeHaar.inv := by
    constructor
    unfold Measure.inv
    rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]
  exact XuGap.ActualSU2HaarU01.haar_unique _

theorem permute_haar (e : Equiv.Perm ι) :
    let m := Measure.pi (fun _ : ι => gaugeHaar)
    MeasurePreserving (fun u i => u (e i)) m m := by
  have h := measurePreserving_piCongrLeft (fun _ : ι => gaugeHaar) e.symm
  have f : (fun (u : ι → SU2) i => u (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => SU2) e.symm) := by
    funext u i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) e.symm u (e i)).symm
  rw [f]
  exact h

theorem reverse_haar (p : ι → Prop) [DecidablePred p] (e : Equiv.Perm ι) :
    let m := Measure.pi (fun _ : ι => gaugeHaar)
    MeasurePreserving (fun (u : ι → SU2) i => if p i then (u (e i))⁻¹ else u (e i)) m m := by
  let f (i : ι) (u : SU2) := if p i then u⁻¹ else u
  have h (i : ι) : MeasurePreserving (f i) gaugeHaar gaugeHaar := by
    by_cases hi : p i
    · simpa only [f,if_pos hi] using invHaar
    · simpa only [f,if_neg hi] using MeasurePreserving.id gaugeHaar
  exact (measurePreserving_pi _ _ h).comp (permute_haar e)

theorem mp_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {t : X → Y} (ht : MeasurePreserving t μ ν)
    {f : Y → ℝ} (hf : Measurable f) : (∫ x, f (t x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable,ht.map_eq]

#print axioms TwistedVacuum.invHaar
#print axioms TwistedVacuum.permute_haar
#print axioms TwistedVacuum.reverse_haar
#print axioms TwistedVacuum.mp_integral

end TwistedVacuum
end
