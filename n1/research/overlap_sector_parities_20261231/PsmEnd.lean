import PsmClaim
import PsfEnd
import SrkEnd
import OnecGrid

/-!
# Parity on the original fields with the selected central measure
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
open SourcedLimits SectorTests FrameRotation
open ShortSchedule

theorem graded : GradedClaim := by
  intro tr R s M C
  constructor
  · rintro ⟨F,G,k,d,g,h⟩
    exact ⟨F,G,k,d,g,h.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,sym a.2.1⟩⟩
  rintro ⟨F,G,k,d,g,h⟩
  exact ⟨F,G,k,d,g,h.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩⟩

theorem columns : ColumnClaim := by
  intro P E l c z y fr s C
  have b := Recon.builtLattice P E l c s
  obtain ⟨F,_⟩ := (FrameRotation.frame P).mp fr s (z s) b.rotations
  exact (SectorTests.strong s b F (y s) C).trans (graded _ _ _)

theorem from_short : ParitySectors.ShortClaim := by
  intro P E l c a f h
  exact sectors a (fieldsInSectors_of_leaves l Recon.closedLeaves c f (short l c h).2.2)

#print axioms ParitySectors.graded
#print axioms ParitySectors.columns
#print axioms ParitySectors.from_short
end ParitySectors
