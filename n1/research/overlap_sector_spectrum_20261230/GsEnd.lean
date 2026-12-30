import GsDensity
import GsCoordinates
import GsSupport
import GsSymmetry

/-!
# A faithful compact probability model built from the original vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

theorem spectrum_model : SpectrumClaim := by
  intro T s a n
  obtain ⟨S,b⟩ := algebra_exists s a
  obtain ⟨X,t,c,h,g,i⟩ := coordinate_space s a b
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have w := readout g n
  exact ⟨X,t,borel X,c,h,inferInstance,S,g,law T g,b,i,w,
    fun _ u => SectorSpectrum.unique g u w,full_support g s b w,density g s a b i w,
    symmetry g w⟩

#print axioms SectorSpectrum.spectrum_model
end SectorSpectrum
