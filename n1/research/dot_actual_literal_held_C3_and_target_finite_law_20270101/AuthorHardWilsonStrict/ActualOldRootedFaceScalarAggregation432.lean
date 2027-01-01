import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualOldRootedFaceScalarAggregation
variable {X P:Type*} [Fintype X] [DecidableEq X] [Fintype P]
abbrev Hub := {h:X×Finset X // h.1∈h.2}
def fiber (s:Finset X) : {h:Hub (X:=X) // h.val.2=s} ≃ {x:X // x∈s} where
  toFun h := by rcases h with ⟨⟨⟨x,t⟩,hx⟩,rfl⟩; exact ⟨x,hx⟩
  invFun x := ⟨⟨(x.val,s),x.property⟩,rfl⟩
  left_inv h := by rcases h with ⟨⟨⟨x,t⟩,hx⟩,rfl⟩;rfl
  right_inv x := rfl
/-- Every face gets its full coefficient; splitting over its support anchors
    does not alter the action. This holds even in a tiny periodic volume
    where some corners coincide. -/
theorem aggregate (support:P→Finset X) (hn:∀p,(support p).Nonempty) (v:P→ℝ) :
    (∑ h:Hub (X:=X), ∑ p:P, if h.val.2=support p then
      v p/(support p).card else 0) = ∑ p:P,v p := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun h:Hub (X:=X)=>h.val.2=support p)).card=(support p).card := by
    rw [←Fintype.card_coe]
    let e : {h:Hub (X:=X)//h∈Finset.univ.filter (fun h:Hub (X:=X)=>h.val.2=support p)} ≃
        {h:Hub (X:=X)//h.val.2=support p} :=
      Equiv.subtypeEquivRight (by simp)
    rw [Fintype.card_congr (e.trans (fiber (support p))),Fintype.card_coe]
  rw [hc]
  have hp : ((support p).card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (hn p)).ne'
  field_simp
/-- At a fixed root x, each incident face appears exactly once among the
    hub supports, even if several faces have equal supports. -/
theorem root_sum (support:P→Finset X) (v:P→ℝ) (x:X) :
    (∑ h:Hub (X:=X), if h.val.1=x then
      ∑ p:P, if h.val.2=support p then v p else 0 else 0) =
    ∑ p:P, if x∈support p then v p else 0 := by
  classical
  rw [show (∑ h:Hub (X:=X), if h.val.1=x then ∑ p:P, if h.val.2=support p then v p else 0 else 0) =
    ∑ h:Hub (X:=X), ∑ p:P, if h.val.1=x then (if h.val.2=support p then v p else 0) else 0 from by
      apply Finset.sum_congr rfl; intro h _; by_cases hh:h.val.1=x <;> simp [hh]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h:x∈support p
  · rw [if_pos h]
    rw [Finset.sum_eq_single ⟨(x,support p),h⟩]
    · simp
    · intro y _ hy
      by_cases hh:y.val.1=x
      · rw [if_pos hh,if_neg]
        intro he;apply hy;apply Subtype.ext;exact Prod.ext hh he
      · simp [hh]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hh:y.val.1=x
    · rw [if_pos hh,if_neg]
      intro he;exact h (by simpa [hh,he] using y.property)
    · simp [hh]
end ActualOldRootedFaceScalarAggregation
#print axioms ActualOldRootedFaceScalarAggregation.aggregate
#print axioms ActualOldRootedFaceScalarAggregation.root_sum
