import StripBound.Selection

/-! Canonical representatives for the moved and reflected smearing functions. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
theorem time_axis (t : ℝ) : axis 0 t = t • e0 := by
  ext ν
  simp only [component,e0,PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
  split <;> simp

theorem time_flip (x : E4) : FieldNodes.flip x = BoundsSplit.flip 0 x := by
  ext ν
  simp only [FieldNodes.flip,flip_apply,e0,PiLp.sub_apply,PiLp.smul_apply,
    EuclideanSpace.single_apply,smul_eq_mul]
  split <;> first | subst ν;ring | ring

def move (y : E4) (w : Word) : Word := w.map (shiftM y)

def bra (o : Ops) (w : Word) : Word := reflW (fun _ => o.star) 0 w

theorem forall_map {α β : Type*} {R : α → β → Prop} {g : α → β}
    (h : ∀ a b, R a b ↔ b = g a) (a : List α) (b : List β) :
    List.Forall₂ R a b ↔ b = a.map g := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons j a ih =>
    cases b with
    | nil => simp
    | cons k b => simp [h,ih]

theorem moved (y : E4) (w v : Word) : Moved y w v ↔ v = move y w := by
  apply forall_map
  intro a b
  constructor
  · rintro ⟨h,g⟩
    refine Prod.ext h ?_
    ext x
    change b.2 x = a.2 (x-y)
    simpa using g (x-y)
  · rintro rfl
    exact ⟨rfl,fun x => show a.2 (x+y-y) = _ by rw [add_sub_cancel_right]⟩

theorem reflected_word (o : Ops) (w v : Word) : Reflected o w v ↔ v = bra o w := by
  rw [Reflected,bra,reflW,← List.reverse_inj (xs := v),List.reverse_reverse]
  apply forall_map
  intro a b
  constructor
  · rintro ⟨h,g⟩
    refine Prod.ext h ?_
    ext x
    have e := g (BoundsSplit.flip 0 x)
    rw [time_flip,BoundsSplit.flip_flip] at e
    exact e
  · rintro rfl
    refine ⟨rfl,fun x => ?_⟩
    rw [time_flip]
    change conj (a.2 (BoundsSplit.flip 0 (BoundsSplit.flip 0 x))) = conj (a.2 x)
    rw [BoundsSplit.flip_flip]

theorem moved_time (t : ℝ) (w v : Word) : Moved (t • e0) w v ↔ v = slide 0 t w := by
  rw [← time_axis,moved]
  rfl

theorem bra_join (o : Ops) (u v : Word) :
    bra o (u ++ v) = bra o v ++ bra o u := by
  simp only [bra,reflW,List.map_append,List.reverse_append]

theorem bra_time (o : Ops) (t : ℝ) (w : Word) :
    bra o (slide 0 t w) = slide 0 (-t) (bra o w) :=
  reflect_slide _ _ _ _

#print axioms StripBound.time_axis
#print axioms StripBound.time_flip
#print axioms StripBound.move
#print axioms StripBound.bra
#print axioms StripBound.forall_map
#print axioms StripBound.moved
#print axioms StripBound.reflected_word
#print axioms StripBound.moved_time
#print axioms StripBound.bra_join
#print axioms StripBound.bra_time

end StripBound
end
