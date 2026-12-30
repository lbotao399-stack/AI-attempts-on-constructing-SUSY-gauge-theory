import WtStmt
import VcEnd

/-!
# Uniqueness of the supported operator over a given weak intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


theorem range_of_closure (c : ClosureClaim) : RangeClaim := by
  intro T s a E p B
  constructor
  · intro h
    obtain ⟨z,k,e,_⟩ := (characterize s _ (canonical T) B).mp h
    have l : Lifts T z B := ⟨h,fun v hv => by rw [e,self hv]⟩
    obtain ⟨C,⟨m,r,_⟩,_⟩ := isometry s z k
    refine ⟨z,⟨(c s a E p z).1.mp k,l,by rw [lift_unique s l m,r]⟩,?_⟩
    rintro y ⟨w,g,_⟩
    exact ContinuousLinearMap.ext fun v => (agree ((c s a E p y).1.mpr w) g v).trans (e v).symm
  · rintro ⟨_,⟨_,h,_⟩,_⟩
    exact h.1

#print axioms InvariantClosure.range_of_closure
end InvariantClosure
