import TargetWardExponential.Closed

/-! Finite ordered repetitions act on all earlier numerical and field coefficients. The conjugation formula requires no Ward equation and no partition-function division. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
variable {L S : Finset J} {A : J → Table J} {u Z b : Table J}
omit [Fintype J] in
def shifted (u : Table J) (L : Finset J) (A : J → Table J) (Z : Table J) :=
  act p L A Z - conv p (act p L A u) Z

theorem differentiate (z : u ∅ = 0) (h : Pure p u)
    (v : Marked p L A) (q : Disjoint L S) (Z : Table J) :
    Agree S (act p L A (changeBy p u Z)) (changeBy p u (shifted p u L A Z)) := by
  intro s l
  have w : Agree s (act p L A (expTable p (-u)))
      (conv p (expTable p (-u)) (act p L A (-u))) :=
    fun _ t => exp_rule p (by simp [z]) (even_neg p h) (q.mono_right (t.trans l))
  rw [changeBy,act_product p _ _ v (q.mono_right l),
    mul_agree p w (H:=Z) (K:=Z) (fun _ _ => rfl) s (Subset.refl s),
    act_neg,conv_neg,neg_conv,conv_assoc,Pi.neg_apply,changeBy,shifted,conv_sub,Pi.sub_apply]
  abel

abbrev Directions (J : Type*) := List (Finset J × (J → Table J))

def freshOn : Directions J → Finset J → Prop
  | [], _ => True
  | (l,f)::xs, t => Marked p l f ∧ Disjoint l t ∧ freshOn xs (l ∪ t)

def repeated (Z : Table J) : Directions J → Table J
  | [] => Z
  | (l,f)::xs => act p l f (repeated Z xs)

def adjusted (u Z : Table J) : Directions J → Table J
  | [] => Z
  | (l,f)::xs => shifted p u l f (adjusted u Z xs)

theorem repetition (z : u ∅ = 0) (h : Pure p u) (Z : Table J)
    (xs : Directions J) (t : freshOn p xs S) :
    Agree S (repeated p (changeBy p u Z) xs)
      (changeBy p u (adjusted p u Z xs)) := by
  induction xs generalizing S with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    obtain ⟨l,f⟩ := x
    obtain ⟨v,q,r⟩ := t
    intro s b
    rw [repeated,adjusted,act_agree p (A:=f) (L:=l) (S:=S) (ih r) s b,
      differentiate p z h v q _ s b]

end
end TargetWardExponential

#print axioms TargetWardExponential.shifted
#print axioms TargetWardExponential.differentiate
#print axioms TargetWardExponential.Directions
#print axioms TargetWardExponential.freshOn
#print axioms TargetWardExponential.repeated
#print axioms TargetWardExponential.adjusted
#print axioms TargetWardExponential.repetition
