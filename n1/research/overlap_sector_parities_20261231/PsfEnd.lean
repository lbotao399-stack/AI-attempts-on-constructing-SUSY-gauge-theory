import PsfSource
import SfrAll

/-!
# Return both parity dimensions with the actual sector fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}
variable {P : Programme} {E : Euclid P}

theorem sectors : SectorClaim := by
  intro P h i s z D d
  filter_upwards [i s z D d,d.operators] with a k t
  exact ⟨k.1,k.2,source {t.charges with} k.2 (h s z).F_ne⟩

theorem mixture : MixtureClaim := by
  intro P E l c q h s z
  exact source {(q s z).2 with} (mixtureInjective_of_leaves l Recon.closedLeaves c s)
    (h s z).F_ne

#print axioms ParitySectors.sectors
#print axioms ParitySectors.mixture
end ParitySectors
