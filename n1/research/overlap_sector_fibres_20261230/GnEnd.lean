import GnCyclic
import GnGraph
import GnState
import GnIntegral

/-!
# A family of cyclic representations with continuous polynomial coefficients
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

theorem family : FamilyClaim := by
  intro T X t m S g μ s a b r E p
  obtain ⟨F,⟨h,w⟩,_⟩ := states g s a b E p
  choose Q k using fun x => cyclic s (atPoint F x) (w x)
  exact ⟨F,Q,h,fun x => ⟨w x,k x⟩,sections s a b r p h k⟩

#print axioms SectorGNS.family
end SectorGNS
