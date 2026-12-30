import FdContactLimit
import FdContactCost
import FdSlabEnd

/-!
# From individual Euclidean probes to the smooth operator family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients
namespace FieldReconstruction
variable {T : Theory}

theorem contact_field : ContactClaim := by
  intro T B L R M P C S h s k c
  letI := S.normed
  letI := S.inner
  intro U a y
  obtain ⟨E,e,d,z,_,l⟩ := slab_os B M P C S s k c U a y
  have g : SlabCoefficients.Gram E (OsReflection.kernel R h) := by
    intro j i
    rw [e,e,U.inner_map_map,k.2.1]
  refine ⟨E,e,d,fun Q b p t u => ?_⟩
  obtain ⟨J,⟨r,m,v,w⟩,-⟩ := contact_limit _ C P Q (retreat_words M C c) b p t u
  have q := (coefficient_grid B _ C E J z g m).1
  exact ⟨J,⟨r,m,q,v,w,l J q v w⟩,fun _ i => contact_unique i.1 r⟩

#print axioms FieldReconstruction.contact_field
end FieldReconstruction
