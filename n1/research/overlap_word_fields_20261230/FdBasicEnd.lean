import FdBasicClaim
import FdLawEnd

/-!
# Construct the field and the two weak tests used by the common reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem basic_inputs : BasicInputs := by
  intro T I E K W s d a p t h m
  obtain ⟨F,⟨r,b⟩,q⟩ := construct_kernel E K s d a p t
  let S := withField T F
  have j := (word_star (T := S) E).mp ((kernel_star r).mp h)
  have k := (move_iff d r (adjoints W a b j)).mp m
  exact ⟨F,⟨r,b,j,(word_move (T := S) E).mp k⟩,fun G v => q G ⟨v.1,v.2.1⟩⟩

theorem kernel_basic : BasicLaws := by
  intro T I E K W s d a p t h m
  obtain ⟨F,⟨r,b,j,k⟩,-⟩ := basic_inputs E K s d a p t h m
  obtain ⟨u,v,c,g⟩ := energy_from_core (T := withField T F) W s a b j k
  exact ⟨F,⟨r,b,u,v,regular (T := withField T F) W d a b j,c,g⟩,fun G z => reads_unique d a z.1 r z.2.1 b⟩

#print axioms FieldReconstruction.basic_inputs
#print axioms FieldReconstruction.kernel_basic
end FieldReconstruction
