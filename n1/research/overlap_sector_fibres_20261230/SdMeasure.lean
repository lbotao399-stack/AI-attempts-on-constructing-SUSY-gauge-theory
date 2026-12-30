import SdLaws

/-!
# Testing equality of scalar functions after pullback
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

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {π : X → Y}

theorem pull_eq (k : MeasurePreserving π μ ν) {f h : Y → ℂ}
    (mf : Measurable f) (mh : Measurable h) :
    (f =ᵐ[ν] h) ↔ (f ∘ π =ᵐ[μ] h ∘ π) := by
  rw [← k.map_eq]
  exact ae_map_iff k.aemeasurable (measurableSet_eq_fun mf mh)

theorem measured (f : Lp ℂ 2 ν) : Measurable f := (Lp.stronglyMeasurable f).measurable

theorem pull_unique (k : MeasurePreserving π μ ν) (f h : Lp ℂ 2 ν)
    (d : f ∘ π =ᵐ[μ] h ∘ π) : f = h :=
  Lp.ext ((pull_eq k (measured f) (measured h)).mpr d)

#print axioms StandardSpectrum.pull_eq
#print axioms StandardSpectrum.measured
#print axioms StandardSpectrum.pull_unique
end StandardSpectrum
