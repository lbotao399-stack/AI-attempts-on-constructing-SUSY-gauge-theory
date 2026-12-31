import TargetShortDistance.Tests

/-! The actual doubled word, with a separation chosen in units of the test support. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def imageTest (d : ℝ) (f : Test) : Test := moved d (reflected f)

theorem image_time (d : ℝ) {f : Test} {x : Space} (hx : x ∈ tsupport (imageTest d f)) :
    ∃ y ∈ tsupport f, x 3 = d - y 3 := by
  rw [imageTest,moved_support,reflected_support] at hx
  refine ⟨flip (x - d • time),hx,?_⟩
  simp [reverse_time, time]

def turn (o : Ops V) (e : V × Test) : V × Test := (o.star e.1,reflected e.2)

def shift (d : ℝ) (e : V × Test) : V × Test := (e.1,moved d e.2)

def twice (o : Ops V) (d : ℝ) (w : Word V) : Word V :=
  (w.map (shift d ∘ turn o)).reverse ++ w

theorem reflect_word (o : Ops V) (w : Word V) :
    Reflected o w (w.map (turn o)).reverse := by
  rw [Reflected,List.reverse_reverse]
  induction w with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons ⟨rfl,fun x => ?_⟩ ih
    exact (reflected_apply _ _).trans (by rw [involution])

omit [AddCommGroup V] [Module ℂ V] in
theorem shift_word (d : ℝ) (w : Word V) : Earlier (-d) w (w.map (shift d)) := by
  induction w with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons ⟨rfl,fun x => ?_⟩ ih
    change moved d a.2 (x - -d • time) = _
    rw [moved_apply,neg_smul,sub_neg_eq_add,add_sub_cancel_right]

structure Slab (R : ℝ) (w : Word V) : Prop where
  ordered : Decreasing w
  bound : ∀ e ∈ w, ∀ x ∈ tsupport e.2, x 3 ≤ R

theorem Slab.double (o : Ops V) {R d : ℝ} {w : Word V} (h : Slab R w) (hd : 2 * R < d) :
    Doubled o w (twice o d w) := by
  refine ⟨(w.map (turn o)).reverse,_, -d, reflect_word o w, shift_word d _, ?_, ?_⟩
  · rw [List.map_reverse,List.map_map]
    rfl
  unfold twice
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with left | right
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp left)
      exact compact_moved d (compact_reflected (h.ordered.1 _ he))
    · exact h.ordered.1 _ right
  rw [List.pairwise_append,List.pairwise_reverse,List.pairwise_map]
  refine ⟨h.ordered.2.imp ?_,h.ordered.2,?_⟩
  · intro a b hab x hx y hy
    obtain ⟨u,hu,hux⟩ := image_time d (f := b.2) hx
    obtain ⟨v,hv,hvy⟩ := image_time d (f := a.2) hy
    linarith [hab v hv u hu]
  · intro a ha b hb x hx y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    obtain ⟨u,hu,hux⟩ := image_time d (f := e.2) hx
    linarith [h.bound e he u hu,h.bound b hb y hy]

end
end TargetReconstruction.ShortTest
