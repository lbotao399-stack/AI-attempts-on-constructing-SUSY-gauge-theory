import OsFourBuild
import OsFourRead
import OsFourUnique
import OsSlabEnd

/-!
# Euclidean word translations determine the strongly continuous Minkowski translation group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem translations_unique : UniqueTranslationsClaim := by
  intro L R M S P U Q V r s
  letI := S.normed
  letI := S.inner
  letI := S.complete
  obtain rfl := same_heat r s
  exact ⟨rfl,all_unique r.1 s.1 (same_space r s)⟩

theorem spacetime : SpacetimeClaim := by
  intro L R D d b M h
  obtain ⟨S,e,v,a,c⟩ := full R D d b M h
  exact ⟨S,e,v,c,four a⟩

#print axioms OsReflection.translations_unique
#print axioms OsReflection.spacetime
end OsReflection
