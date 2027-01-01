import ReadingFit.Word

/-! The character argument applies at every number of slots. In particular it never requires that a derivative of the band preserve the spin splitting. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {P : Symbol}

theorem AtOrigin.all_slots (h : AtOrigin P) : Unitri weight (tensor P) := by
  intro x l
  induction l generalizing x with
  | nil => exact fun _ => rfl
  | cons p l ih =>
    intro b
    have u (q : Atom) (hq : degree q ≤ degree p) :
        tensor P (fixFirst q x) l = x (q::l) := by
      apply ih
      intro z hz
      apply b (q::z)
      simp only [weight]
      omega
    rw [test_cons]
    have v : Before degree (degree p) (fun q => tensor P (fixFirst q x) l) := by
      intro q hq
      refine (u q hq.le).trans ?_
      apply b (q::l)
      simp only [weight]
      omega
    exact (h.tri _ _ v).trans (u p le_rfl)

theorem AtOrigin.through (h : AtOrigin P) (x : ArrayRow) (d : ℕ) :
    Before weight d (tensor P x) ↔ Before weight d x :=
  h.all_slots.iff_before x d

theorem AtOrigin.leading (h : AtOrigin P) (x : ArrayRow) (l : Word)
    (v : Before weight (weight l) (tensor P x)) :
    tensor P x l = x l :=
  h.all_slots _ _ (h.all_slots.reflects v)

end ReadingFit

#print axioms ReadingFit.AtOrigin.all_slots
#print axioms ReadingFit.AtOrigin.through
#print axioms ReadingFit.AtOrigin.leading
