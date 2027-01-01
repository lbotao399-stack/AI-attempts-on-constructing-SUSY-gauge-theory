import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic
noncomputable section
namespace ActualOldRootedFaceIncidence
variable {X A:Type*} [AddGroup X] [Fintype X] [DecidableEq X] [Fintype A]
/-- Literal four-corner face support has at most four faces per orientation
    incident to any root, uniformly in torus period and including coincident
    corners. -/
theorem four_corner_cap (offset:A→Fin 4→X) (support:X×A→Finset X)
    (h:∀ p x,x∈support p ↔ ∃ k:Fin 4,x=p.1+offset p.2 k) (x:X):
    Fintype.card {p:X×A//x∈support p} ≤ 4*Fintype.card A := by
  classical
  let f : {p:X×A//x∈support p} → Fin 4 × A :=
    fun p=>⟨((h p.val x).mp p.property).choose,p.val.2⟩
  have hf : Function.Injective f := by
    intro p q hp
    have h1 : (f p).1 = (f q).1 := congrArg Prod.fst hp
    have h2 : p.val.2 = q.val.2 := by
      have h2' : (f p).2=(f q).2 := congrArg Prod.snd hp
      exact h2'
    have ep : x=p.val.1+offset p.val.2 (f p).1 := ((h p.val x).mp p.property).choose_spec
    have eq : x=q.val.1+offset q.val.2 (f q).1 := ((h q.val x).mp q.property).choose_spec
    rw [h2,h1] at ep
    have h3 : p.val.1=q.val.1 := add_right_cancel (ep.symm.trans eq)
    exact Subtype.ext (Prod.ext h3 h2)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hf
end ActualOldRootedFaceIncidence
#print axioms ActualOldRootedFaceIncidence.four_corner_cap
