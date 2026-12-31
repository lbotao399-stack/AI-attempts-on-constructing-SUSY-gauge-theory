import PsfClaim
import PsnEnd

/-!
# The nonzero top component and field injectivity witness a nonzero supercharge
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

theorem nonzero (a : ChargeLaws T) (i : FieldInjective T) (b : T.F ≠ 0) : T.Q 0 ≠ 0 := by
  intro z
  have e : T.δ 0 (T.lam 1) = 0 := by
    apply i
    intro f _
    rw [← (a.variation 0 _ f).1,z,zero_mul,mul_zero,sub_zero]
  exact b (by rw [Theory.F,e,smul_zero])

theorem source : SourceClaim := by
  intro T a i f
  exact infinite a ⟨0,nonzero a i f⟩

theorem sym : SymClaim := by
  intro T h
  exact source {h with} h.field_injective h.F_ne

#print axioms ParitySectors.nonzero
#print axioms ParitySectors.source
#print axioms ParitySectors.sym
end ParitySectors
