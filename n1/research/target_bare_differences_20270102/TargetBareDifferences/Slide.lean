import TargetBareDifferences.Substitution

/-! A gluino step is two steps on the lattice of links, at every period. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

def moveLinks (z : Point) (U : Links) : Links :=
  fun e => U (e.1 + z + z, e.2)

theorem wires_slide (z : Point) : Wires (moveLinks z) :=
  fun e => Or.inl ⟨(e.1 + z + z,e.2), fun _ => rfl⟩

def movedID (z : Point) (q : ComponentID) : ComponentID := (q.1 + z, q.2)

def moveOdd (z : Point) : Gluinos →ₐ[ℂ] Gluinos := relabel (movedID z)

theorem slide_generator (z : Point) (q : ComponentID) :
    moveOdd z (bareGluino q) = bareGluino (q.1 + z,q.2) := relabel_generator _ _

def slide (z : Point) : End := substitute (wires_slide z) (movedID z)

theorem slide_eval (z : Point) (v : Bare) (U : Links) :
    (slide z v).val U = moveOdd z (v.val (moveLinks z U)) := rfl

theorem moveOdd_add (z t : Point) :
    (moveOdd z).comp (moveOdd t) = moveOdd (t+z) := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.basisSingleOne.ext
  intro q
  change moveOdd z (moveOdd t (bareGluino q)) = moveOdd (t+z) (bareGluino q)
  simp [slide_generator, add_assoc]

theorem slide_add (z t : Point) (v : Bare) : slide z (slide t v) = slide (t+z) v := by
  apply Subtype.ext
  funext U
  have hl : moveLinks t (moveLinks z U) = moveLinks (t+z) U := by
    funext e
    unfold moveLinks
    congr 2
    funext i; simp only [Pi.add_apply]; ring
  rw [slide_eval, slide_eval, hl, ← AlgHom.comp_apply, moveOdd_add]
  rfl

theorem slide_zero (v : Bare) : slide 0 v = v := by
  have hid : movedID 0 = id := by ext q <;> simp [movedID]
  have hl (U : Links) : moveLinks 0 U = U := by ext e; simp [moveLinks]
  apply Subtype.ext
  funext U
  rw [slide_eval, hl, moveOdd, hid, rename_id]
  rfl

theorem slide_cancel (z : Point) (v : Bare) : slide z (slide (-z) v) = v := by
  rw [slide_add, neg_add_cancel, slide_zero]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.moveLinks
#print axioms TargetBareDifferences.wires_slide
#print axioms TargetBareDifferences.movedID
#print axioms TargetBareDifferences.moveOdd
#print axioms TargetBareDifferences.slide_generator
#print axioms TargetBareDifferences.slide
#print axioms TargetBareDifferences.slide_eval
#print axioms TargetBareDifferences.moveOdd_add
#print axioms TargetBareDifferences.slide_add
#print axioms TargetBareDifferences.slide_zero
#print axioms TargetBareDifferences.slide_cancel
