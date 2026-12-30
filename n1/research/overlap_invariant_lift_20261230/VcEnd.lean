import VcMain
import VcMaxClaim
import VcReverse
import VcSupport

/-!
# Maximal abelianness in the supported operator algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem generators : GeneratorTest := by
  intro T s E p z
  rw [proj_unique p]
  refine ⟨fun k => ⟨⟨k.1,k.2.1⟩,?_⟩,fun h => from_commute h.1.1 h.1.2 h.2⟩
  intro A r v
  obtain ⟨D,_,d⟩ := dual s r
  exact DFunLike.congr_fun (commutes_with s k r d) v

theorem maximal : Maximal := by
  intro T s a z
  constructor
  · intro k
    refine ⟨⟨k.1,k.2.1⟩,?_⟩
    intro y l
    obtain ⟨B,⟨h,_⟩,_⟩ := isometry s z k
    obtain ⟨C,⟨j,_⟩,_⟩ := isometry s y l
    exact commute s a k l h j
  · rintro ⟨g,m⟩
    refine (generators s _ (canonical T) z).mpr ⟨g,?_⟩
    intro A p v
    obtain ⟨D,_,d⟩ := dual s p
    exact DFunLike.congr_fun (m _ (compressed_corner s a p d)) v

#print axioms VacuumCorner.generators
#print axioms VacuumCorner.maximal
end VacuumCorner
