import GsClaim
import DmLaw

/-!
# The norm closed commutative star subalgebra of weak tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

theorem algebra_exists (s : Seed T) (a : Graded T) :
    ∃ S : StarSubalgebra ℂ (T.H →L[ℂ] T.H), AlgebraOf T S := by
  obtain ⟨u,_,r,k,l⟩ := full s a
  let S : StarSubalgebra ℂ (T.H →L[ℂ] T.H) :=
    { carrier := {B | Single T B}
      mul_mem' := fun p q => (l _ _ p q).2.1
      add_mem' := fun p q => (l _ _ p q).1
      algebraMap_mem' := fun c => by rw [Algebra.algebraMap_eq_smul_one];exact k _ u c
      star_mem' := fun p => r _ p }
  exact ⟨S,fun _ => Iff.rfl⟩

theorem closed_tests {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (b : AlgebraOf T S) :
    IsClosed (S : Set (T.H →L[ℂ] T.H)) := by
  rw [← closure_subset_iff_isClosed]
  intro B h
  apply (b B).mpr
  intro V f g p r v hv w hw
  let x : T.H := T.field V f v
  let y : T.H := T.field (T.star V) g w
  have ca : Continuous (fun A : T.H →L[ℂ] T.H => ⟪(w : T.H),A x⟫_ℂ) := by fun_prop
  have cd : Continuous (fun A : T.H →L[ℂ] T.H => ⟪y,A (v : T.H)⟫_ℂ) := by fun_prop
  exact closure_minimal (fun A e => (b A).mp e V f g p r v hv w hw) (isClosed_eq ca cd) h

def modelAlgebra (s : Seed T) (a : Graded T)
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (b : AlgebraOf T S) :
    CommCStarAlgebra S :=
  letI := closed_tests b
  { (inferInstance : CStarAlgebra S) with
    mul_comm := fun x y => Subtype.ext ((full s a).2.2.2.2 _ _
      ((b _).mp x.2) ((b _).mp y.2)).2.2 }

#print axioms SectorSpectrum.algebra_exists
#print axioms SectorSpectrum.closed_tests
#print axioms SectorSpectrum.modelAlgebra
end SectorSpectrum
