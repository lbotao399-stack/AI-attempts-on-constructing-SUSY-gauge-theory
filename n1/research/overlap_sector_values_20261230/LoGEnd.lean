import LoFlat
import LoPatch
import LoEnd

/-!
# From unprojected analytic Euclidean words to the full Poincaré commutation law
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum VacuumCorner LorentzCorner
namespace LorentzGerm

theorem word : WordClaim := by
  intro T K h E p
  rw [proj_unique p]
  intro F g
  obtain ⟨c,o,i⟩ := disc (project_patch h g)
  refine ⟨fun a => Subtype.ext (c a),?_,i⟩
  intro e
  apply Subtype.ext
  apply o
  rw [e,map_neg]

theorem group : GroupClaim := by
  intro T K ι v F h d
  have k : Invariant T := by
    intro w p A
    apply extend_fixed d.1 A _ w p
    intro i
    rw [shift h _ (canonical T) _ _ (d.2 i).1]
    exact (word h _ (canonical T) _ (d.2 i).2).2.2 A
  exact ⟨k,fun s c => symmetry s c k⟩

#print axioms LorentzGerm.word
#print axioms LorentzGerm.group
end LorentzGerm
