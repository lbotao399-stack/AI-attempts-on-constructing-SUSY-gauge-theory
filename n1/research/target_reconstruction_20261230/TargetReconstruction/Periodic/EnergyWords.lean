import TargetReconstruction.Periodic.Nodes

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

variable {V : Type}

/-- Translate a test towards the past. -/
def move (t : ℝ) := shift (-t • e₃)

theorem axis (t : ℝ) : (t • e₃) 3 = t := by simp [e₃]

theorem move_move (s t : ℝ) (f : Test) : move s (move t f) = move (s+t) f := by
  ext x
  unfold move
  rw [shift_apply, shift_apply, shift_apply, sub_sub, neg_add, add_smul]

theorem move_zero (f : Test) : move 0 f = f := by
  ext x
  simp [move, shift_apply]

theorem back_cons (t : ℝ) (v : V) (f : Test) (w : Word V) :
    back t ((v,f) :: w) = (v, move t f) :: back t w := rfl

theorem back_back (s t : ℝ) (w : Word V) : back s (back t w) = back (s+t) w := by
  induction w with
  | nil => rfl
  | cons p w ih => obtain ⟨v,f⟩ := p; rw [back_cons, back_cons, back_cons, ih, move_move]

theorem back_zero (w : Word V) : back 0 w = w := by
  induction w with
  | nil => rfl
  | cons p w ih => obtain ⟨v,f⟩ := p; rw [back_cons, ih, move_zero]

theorem back_append (t : ℝ) (u v : Word V) : back t (u ++ v) = back t u ++ back t v := List.map_append

theorem eq_back {t : ℝ} {w w' : Word V} (h : Earlier t w w') : w' = back t w := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    refine List.cons_eq_cons.2 ⟨Prod.ext h.1 (SchwartzMap.ext fun x => ?_), ih⟩
    rw [shift_apply, ← h.2]; simp [e₃]

theorem compact_move {f : Test} (h : HasCompactSupport f) (t : ℝ) : HasCompactSupport (move t f) :=
  h.comp_homeomorph (Homeomorph.subRight (-t • e₃))

theorem move_supp {t : ℝ} {f : Test} {x : Space} (h : x ∈ tsupport (move t f)) :
    x - (-t • e₃) ∈ tsupport f := by
  have : tsupport (move t f) ⊆ (fun x => x - (-t • e₃)) ⁻¹' tsupport f :=
    closure_minimal (fun x hx => subset_tsupport _ hx) ((isClosed_tsupport _).preimage (by fun_prop))
  exact this h

theorem size_move (r : ℕ) (t : ℝ) (f : Test) : size r (move t f) ≤ size r f := by
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun n hn => ?_
  refine le_trans ?_ (Seminorm.le_finset_sup_apply hn)
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have : iteratedFDeriv ℝ n (move t f) x = iteratedFDeriv ℝ n f (x - (-t • e₃)) :=
    iteratedFDeriv_comp_sub n _ x
  rw [this]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (x - (-t • e₃))

theorem back_ordered {t : ℝ} {w : Word V} (h : Decreasing w) : Decreasing (back t w) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact compact_move (h.1 q hq) _
  · unfold back
    rw [List.pairwise_map]
    refine h.2.imp fun {p q} hpq x hx y hy => ?_
    have := hpq _ (move_supp hx) _ (move_supp hy)
    rw [PiLp.sub_apply, PiLp.sub_apply] at this
    linarith

theorem back_supp {t : ℝ} {w : Word V} {p : V × Test} (hp : p ∈ back t w) {x : Space} (hx : x ∈ tsupport p.2) :
    ∃ q ∈ w, ∃ y ∈ tsupport q.2, x 3 = y 3 - t := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  refine ⟨q, hq, _, move_supp hx, ?_⟩
  rw [PiLp.sub_apply, axis]; ring

theorem back_past {t : ℝ} (ht : 0 ≤ t) {w : Word V} (h : Past w) : Past (back t w) :=
  ⟨back_ordered h.1, fun p hp x hx => by
    obtain ⟨q, hq, y, hy, e⟩ := back_supp hp hx
    linarith [h.2 q hq y hy]⟩

theorem mirror_sq (x : Space) : mirror 3 (mirror 3 x) = x := by
  ext μ; simp only [mirror_apply]; split <;> simp_all

theorem mirror_move (t : ℝ) (f : Test) : mirrorT 3 (move t f) = move (-t) (mirrorT 3 f) := by
  have h : mirror 3 e₃ = -e₃ := by
    ext μ; by_cases a : μ = 3 <;> simp [mirror_apply, a, e₃]
  ext x
  simp [move, mirrorT_apply, shift_apply, map_sub, h]

theorem compact_refl {f : Test} (h : HasCompactSupport f) : HasCompactSupport (mirrorT 3 f) := by
  have : HasCompactSupport fun x => f (mirror 3 x) := h.comp_homeomorph (mirror 3).toHomeomorph
  exact this.comp_left (g := conj) (map_zero _)

theorem refl_supp {f : Test} {x : Space} (h : x ∈ tsupport (mirrorT 3 f)) : mirror 3 x ∈ tsupport f := by
  have : tsupport (mirrorT 3 f) ⊆ mirror 3 ⁻¹' tsupport f := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (mirror 3).continuous)
    intro h0
    apply hy
    rw [mirrorT_apply, h0, map_zero]
  exact this h

theorem ordered_append {u v : Word V} (hu : Decreasing u) (hv : Decreasing v)
    (h : ∀ p ∈ u, ∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, y 3 < x 3) : Decreasing (u ++ v) :=
  ⟨fun p hp => (List.mem_append.1 hp).elim (hu.1 p) (hv.1 p), List.pairwise_append.2 ⟨hu.2, hv.2, h⟩⟩

/-- A word supported in the past. -/
abbrev Pos (V : Type) := {w : Word V // Past w}

def translate (t : ℝ) (ht : 0 ≤ t) (w : Pos V) : Pos V := ⟨back t w.1, back_past ht w.2⟩

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

/-- Reverse a word and reflect each field. -/
def rf (o : Ops V) (w : Word V) : Word V := (w.map fun p => (o.star p.1, mirrorT 3 p.2)).reverse

theorem reflected_rf (o : Ops V) (w : Word V) : Reflected o w (rf o w) := by
  unfold Reflected rf
  rw [List.reverse_reverse, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun p _ => ⟨rfl, fun x => ?_⟩
  rw [flip_eq_mirror, mirrorT_apply, mirror_sq]

theorem eq_rf {w w' : Word V} (h : Reflected o w w') : w' = rf o w := by
  have : w'.reverse = w.map fun p => (o.star p.1, mirrorT 3 p.2) := by
    unfold Reflected at h
    generalize w'.reverse = v at h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      refine List.cons_eq_cons.2 ⟨Prod.ext h.1 (SchwartzMap.ext fun x => ?_), ih⟩
      have := h.2 (mirror 3 x)
      rw [flip_eq_mirror, mirror_sq] at this
      exact this
  unfold rf
  rw [← this, List.reverse_reverse]

theorem rf_cons (o : Ops V) (v : V) (f : Test) (w : Word V) :
    rf o ((v,f) :: w) = rf o w ++ [(o.star v, mirrorT 3 f)] := by simp [rf]

theorem rf_back (o : Ops V) (t : ℝ) (w : Word V) : rf o (back t w) = back (-t) (rf o w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨v,f⟩ := p
    rw [back_cons, rf_cons, ih, rf_cons, back_append, back_cons, mirror_move]; rfl

theorem rf_ordered {w : Word V} (h : Decreasing w) : Decreasing (rf o w) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp); exact compact_refl (h.1 q hq)
  · unfold rf
    rw [List.pairwise_reverse, List.pairwise_map]
    refine h.2.imp fun {p q} hpq x hx y hy => ?_
    have := hpq _ (refl_supp hy) _ (refl_supp hx)
    rw [mirror_apply, if_pos rfl, mirror_apply, if_pos rfl] at this
    linarith

theorem rf_supp {w : Word V} {p : V × Test} (hp : p ∈ rf o w) {x : Space} (hx : x ∈ tsupport p.2) :
    ∃ q ∈ w, ∃ y ∈ tsupport q.2, x 3 = -y 3 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  refine ⟨q, hq, _, refl_supp hx, ?_⟩
  rw [mirror_apply, if_pos rfl, neg_neg]

theorem rf_future {w : Word V} (hw : Past w) : ∀ p ∈ rf o w, ∀ x ∈ tsupport p.2, 0 < x 3 := by
  intro p hp x hx
  obtain ⟨q,hq,y,hy,e⟩ := rf_supp hp hx
  linarith [hw.2 q hq y hy]

theorem join_ordered {u v : Word V} (hu : Past u) (hv : Past v) : Decreasing (rf o u ++ v) :=
  ordered_append (rf_ordered hu.1) hv.1 fun p hp q hq x hx y hy =>
    (hv.2 q hq y hy).trans (rf_future hu p hp x hx)

theorem val_back (h : ValueLaws o G) {w : Word V} (hw : Decreasing w) (t : ℝ) : value G (back t w) = value G w := by
  refine h.translation (-t • e₃) _ _ hw ?_
  unfold back
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by rw [shift_apply, add_sub_cancel_right]⟩

end Energy
end
end TargetReconstruction.Periodic
