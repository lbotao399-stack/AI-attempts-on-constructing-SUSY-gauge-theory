import TargetLabelMotion.Slot

/-! Relabelling the fixed spectators in place, with no change to any test function. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {R T U : Type}

def relabel (g : R → T) (w : Word R) : Word T := w.map fun e => (g e.1,e.2)

theorem relabel_ok (g : R → T) {w : Word R} (h : Disjoined w) : Disjoined (relabel g w) := by
  simp only [relabel, Disjoined, List.forall_mem_map, List.pairwise_map]
  exact h

theorem slot_ok {l r : Word R} {f : Test} {v : R} (h : Disjoined (l ++ (v,f) :: r)) (u : R) :
    Disjoined (l ++ (u,f) :: r) := by
  simp only [Disjoined, List.forall_mem_append, List.forall_mem_cons,
    List.pairwise_append, List.pairwise_cons] at h ⊢
  exact h

variable [Zero R] [Zero T] [Zero U]

def Slot.map (q : Slot R) (g : R → T) : Slot T where
  left := relabel g q.left
  right := relabel g q.right
  f := q.f
  ok := by
    apply slot_ok (v := g 0)
    simpa only [relabel, List.map_append, List.map_cons] using relabel_ok g q.ok

theorem Slot.fill_map (q : Slot R) (g : R → T) (r : R) :
    (q.map g).fill (g r) = relabel g (q.fill r) := by
  simp only [Slot.fill, Slot.map, relabel, List.map_append, List.map_cons]

theorem Slot.map_map (q : Slot R) (g : R → T) (f : T → U) :
    (q.map g).map f = q.map (f ∘ g) := by
  simp [Slot.map, relabel, Function.comp_def]

theorem relabel_all {W : Word R → ℂ} {g : R → R}
    (a : ∀ (q : Slot R) r, W (q.fill (g r)) = W (q.fill r)) (p w : Word R)
    (h : Disjoined (p ++ w)) : W (p ++ relabel g w) = W (p ++ w) := by
  induction w generalizing p with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨u,f⟩
    have e := a ⟨p,f,w,slot_ok h 0⟩ u
    have ok : Disjoined ((p ++ [(g u,f)]) ++ w) := by
      simpa only [List.append_assoc,List.singleton_append] using slot_ok h (g u)
    refine Eq.trans ?_ e
    simpa only [Slot.fill, List.append_assoc,List.singleton_append,relabel,List.map_cons] using ih (p ++ [(g u,f)]) ok

end
end TargetLabelMotion

#print axioms TargetLabelMotion.relabel
#print axioms TargetLabelMotion.relabel_ok
#print axioms TargetLabelMotion.slot_ok
#print axioms TargetLabelMotion.Slot.map
#print axioms TargetLabelMotion.Slot.fill_map
#print axioms TargetLabelMotion.Slot.map_map
#print axioms TargetLabelMotion.relabel_all
