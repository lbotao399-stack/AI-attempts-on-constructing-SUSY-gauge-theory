import SdRefine
import SdEnd
import SdRotate

/-!
# The sign and the period hold at every point of a standard Borel model
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

theorem signed_resolution : SignedResolution := by
  intro X t c y m b μ r p q σ f a h u j v
  obtain ⟨d,ν,k,_,_,_,_,l⟩ := resolution μ r p q
  let π := fun x => (f x,d x,d (σ x),d (σ (σ x)),d (σ (σ (σ x))))
  have e : Continuous π := by unfold π;fun_prop
  have z := isCompact_range e
  have w := refine_by l π (fun y => y.2.1) e.measurable (by fun_prop) rfl
  have action (x : X) : turn (π x) = π (σ x) := by
    change (-f x,d (σ x),d (σ (σ x)),d (σ (σ (σ x))),d x) =
      (f (σ x),d (σ x),d (σ (σ x)),d (σ (σ (σ x))),d (σ (σ (σ (σ x)))))
    rw [v,u]
  have inv := push_action σ turn h w.1 turn.continuous.measurable (funext action)
  refine ⟨π,μ.map π,turn,inferInstance,isProbabilityMeasure_map e.measurable.aemeasurable,
    e,z,?_,w,inv,MeasurePreserving.symm turn.toMeasurableEquiv inv,
    period,fun _ => rfl,fun _ => rfl,action⟩
  rw [Measure.map_apply e.measurable z.measurableSet,Set.preimage_range,measure_univ]

#print axioms StandardSpectrum.signed_resolution
end StandardSpectrum
