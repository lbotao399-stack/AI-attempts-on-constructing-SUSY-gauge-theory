import FdLawBuild
import FdLawMotion
import FdLawLocal
import FdTestEnd
import FdEnergyEnd

/-!
# Smeared operators on the full domain from finite scalar word tests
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

theorem entries : EntriesClaim := by
  intro T I E K F d r
  exact ⟨kernel_star r,fun a => ⟨move_iff d r a,lorentz_iff d r a,local_iff d r a⟩⟩

theorem kernel_laws : KernelLaws := by
  intro T I E K W s d a p t h m l u
  obtain ⟨F,⟨r,b⟩,q⟩ := construct_kernel E K s d a p t
  let S := withField T F
  have j := (entries d r).1.mp h
  have star : Adjoints S := adjoints W a b ((word_star (T := S) E).mp j)
  obtain ⟨x,y,z⟩ := (entries d r).2 star
  obtain ⟨_,move,g,lor,graded⟩ := reconstruct_words (T := S) E d a b j
    (x.mp m) (y.mp l) (z.mp u)
  refine ⟨F,⟨r,b,star,move,g,lor,graded,?_,?_⟩,fun G v => q G ⟨v.1,v.2.1⟩⟩
  · exact generator b star move
  · exact energy s b star move

#print axioms FieldReconstruction.entries
#print axioms FieldReconstruction.kernel_laws
end FieldReconstruction
