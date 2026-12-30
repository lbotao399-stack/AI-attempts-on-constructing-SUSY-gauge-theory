import SdPull
import SdSets

/-!
# A compactly supported standard Borel probability retaining every event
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

theorem resolution : ResolutionClaim := by
  intro X t c y m b μ r p q
  obtain ⟨d,h⟩ := countable_tests μ
  let π : X → ℕ → ℂ := fun x n => d n x
  have k : Continuous π := continuous_pi fun n => (d n).continuous
  have w : MeasurePreserving π μ (μ.map π) := ⟨k.measurable,rfl⟩
  have e := isCompact_range k
  refine ⟨π,μ.map π,k,inferInstance,isProbabilityMeasure_map w.measurable.aemeasurable,
    e,?_,resolve w (pull_onto π w d (fun _ _ => rfl) h)⟩
  rw [Measure.map_apply w.measurable e.measurableSet,Set.preimage_range,measure_univ]

#print axioms StandardSpectrum.resolution
end StandardSpectrum
