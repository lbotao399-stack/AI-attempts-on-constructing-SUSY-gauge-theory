import SmpLower
import SmpUpper
import CutEnd

/-!
# A single central resolution detects null fields and yields the selected limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {C : Central M.T} {A : Set (Sample M.T)}

theorem columns : ColumnClaim := by
  intro S G o M b F C
  obtain ⟨W,a⟩ := sectors b.spaces b.rotations b.fields b.relativity b.locality C
  have e := (report_iff C).trans (batches b.spaces b.fields C ⟨W,a.1⟩).2
  constructor
  · intro h
    obtain ⟨d,t⟩ := of_columns b F a.1 h
    exact ⟨d,e.mpr t⟩
  · rintro ⟨d,t⟩
    exact to_columns b F d (e.mp t)

theorem strong : StrongClaim := by
  intro tr R s G o M b F y C
  obtain ⟨W,a⟩ := sectors b.spaces b.rotations b.fields b.relativity b.locality C
  have e := (report_iff C).trans (batches b.spaces b.fields C ⟨W,a.1⟩).2
  rw [columns b F C]
  constructor
  · rintro ⟨d,r⟩
    exact (finite_strong s b d y C).mpr (e.mp r)
  · intro h
    have d : NullBound M := by
      obtain ⟨W,u,_,_,a,_⟩ := h
      letI := C.prob
      have g : ∀ᵐ _x ∂C.μ, NullBound M := a.null
      exact g.exists.choose_spec
    exact ⟨d,e.mpr ((finite_strong s b d y C).mp h)⟩

#print axioms SectorTests.columns
#print axioms SectorTests.strong
end SectorTests
