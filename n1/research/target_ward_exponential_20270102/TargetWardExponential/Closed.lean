import TargetWardExponential.Numbers

/-! Two commuting marked operations on the corrected exterior. The equations on the larger sublists provide exactly the data needed to differentiate. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {L M S : Finset J} {A B : J → Table J} {b c u Z : Table J}
theorem double_zero (F : Table J)
    (a : Agree (L ∪ S) F 0) (A : J → Table J) : Agree S (act p L A F) 0 := by
  have h := act_agree p (A:=A) a
  have t : act p L A 0 = 0 := by
    have e (i : J) : mark p i 0 = 0 := by funext; simp [mark]
    simp only [act,along,e,conv_zero,sum_const_zero]
  rw [t] at h
  exact h

theorem corrected [Fintype J] (h : Disjoint L M) (q : Disjoint L S) (r : Disjoint M S)
    (a : Marked p L A) (d : Marked p M B) (z : u ∅ = 0) (k : Pure p u)
    (e : Agree (M ∪ S) (act p L A u) b) (f : Agree (L ∪ S) (act p M B u) c)
    (v : Ward p L (M ∪ S) A b Z) (w : Ward p M (L ∪ S) B c Z) :
    Agree S (commutator p L A M B (changeBy p u Z)) 0 ∧
    Agree S (bracket p L A M B (changeBy p u Z)) 0 ∧
    Agree S (bracket p L A M B u) (act p L A c - act p M B b) := by
  have i := cancel p a (disjoint_union_right.mpr ⟨h,q⟩) z k v e
  have j := cancel p d (disjoint_union_right.mpr ⟨h.symm,r⟩) z k w f
  have y : Agree S (commutator p L A M B (changeBy p u Z)) 0 := by
    intro s l
    rw [commutator,Pi.sub_apply,double_zero p _ j A s l,double_zero p _ i B s l,sub_self]
    rfl
  refine ⟨y,?_,bracket_number p h q r a d e f⟩
  intro s l
  rw [← commutator_eq p _ h (q.mono_right l) (r.mono_right l) a d]
  exact y s l

end
end TargetWardExponential

#print axioms TargetWardExponential.double_zero
#print axioms TargetWardExponential.corrected
