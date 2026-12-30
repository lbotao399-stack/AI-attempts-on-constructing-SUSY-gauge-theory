import GnAssemble
import GnIsometry
import GnEnd

/-!
# The integrated GNS reconstruction of the physical Hilbert space
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]


theorem total : TotalClaim := by
  intro T X t c m d S g μ s a b r E p
  obtain ⟨F,Q,j,k,h⟩ := family g s a b r E p
  obtain ⟨L,l⟩ := integral_space g s b r Q h
  exact ⟨F,Q,L,j,fun x => ⟨(k x).1,(k x).2,closable s (k x).2⟩,h,l,isometric l⟩

#print axioms SectorIntegral.total
end SectorIntegral
