import TargetReconstruction.Periodic.Nodes

/-! # Moving fields and separating supports -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

/-- Translate one field. -/
def move (a : Space) (p : V × Test) : V × Test := (p.1, shift a p.2)

theorem move_zero (p : V × Test) : move 0 p = p :=
  Prod.ext rfl (SchwartzMap.ext fun x => by change p.2 (x - 0) = _; rw [sub_zero])

theorem axis (t : ℝ) (μ : Fin 4) : (t • e₃) μ = if μ = 3 then t else 0 := by
  simp [e₃, PiLp.single_apply]

theorem mirror_twice (μ : Fin 4) (x : Space) : mirror μ (mirror μ x) = x := by
  ext ν
  simp only [mirror_apply]
  split <;> simp

theorem mirrorT_twice (μ : Fin 4) (f : Test) : mirrorT μ (mirrorT μ f) = f := by
  ext x
  rw [mirrorT_apply, mirrorT_apply, mirror_twice, starRingEnd_self_apply]

theorem shift_supp {v : Space} {f : Test} {x : Space} (h : x ∈ tsupport (shift v f)) : x - v ∈ tsupport f := by
  have : tsupport (shift v f) ⊆ (fun x => x - v) ⁻¹' tsupport f :=
    closure_minimal (fun x hx => subset_tsupport _ hx) ((isClosed_tsupport _).preimage (by fun_prop))
  exact this h

theorem mirrorT_supp {μ : Fin 4} {f : Test} {x : Space} (h : x ∈ tsupport (mirrorT μ f)) : mirror μ x ∈ tsupport f := by
  have : tsupport (mirrorT μ f) ⊆ mirror μ ⁻¹' tsupport f := by
    refine closure_minimal (fun x hx => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (mirror μ).continuous)
    intro h0
    apply hx
    show star (f (mirror μ x)) = 0
    rw [h0, star_zero]
  exact this h

theorem shift_norm (v : Space) (f : Test) (n : ℕ) :
    SchwartzMap.seminorm ℂ 0 n (shift v f) ≤ SchwartzMap.seminorm ℂ 0 n f := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have : iteratedFDeriv ℝ n (shift v f) x = iteratedFDeriv ℝ n f (x - v) := iteratedFDeriv_comp_sub n v x
  rw [this]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (x - v)

theorem mirrorT_norm (μ : Fin 4) (f : Test) (n : ℕ) :
    SchwartzMap.seminorm ℂ 0 n (mirrorT μ f) ≤ SchwartzMap.seminorm ℂ 0 n f := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have h1 : iteratedFDeriv ℝ n (mirrorT μ f) x = iteratedFDeriv ℝ n (Complex.conjLIE ∘ (f ∘ mirror μ)) x := rfl
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (mirror μ x)

/-- A compactly supported function, translated. -/
theorem compact_shift {f : Test} (h : HasCompactSupport f) (y : Space) : HasCompactSupport (shift y f) :=
  h.comp_homeomorph (Homeomorph.subRight y)

theorem compact_refl {f : Test} (h : HasCompactSupport f) (μ : Fin 4) : HasCompactSupport (mirrorT μ f) := by
  have : HasCompactSupport fun x => f (mirror μ x) := h.comp_homeomorph (mirror μ).toHomeomorph
  exact this.comp_left (g := star) (star_zero _)

theorem size_nonneg (r : ℕ) (f : Test) : 0 ≤ size r f := apply_nonneg _ _

theorem size_le {r : ℕ} {f g : Test}
    (h : ∀ j, SchwartzMap.seminorm ℂ 0 j f ≤ SchwartzMap.seminorm ℂ 0 j g) :
    size r f ≤ size r g := by
  unfold size
  simp only [Seminorm.finset_sup_apply]
  gcongr
  exact h _

theorem size_shift (a : Space) (f : Test) (r : ℕ) : size r (shift a f) ≤ size r f :=
  size_le (shift_norm a f)

theorem back_supp {t : ℝ} {w : Word V} {p : V × Test} (hp : p ∈ back t w) {x : Space}
    (hx : x ∈ tsupport p.2) : ∃ q ∈ w, ∃ y ∈ tsupport q.2, x 3 = y 3 - t := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  refine ⟨q, hq, _, shift_supp hx, ?_⟩
  rw [PiLp.sub_apply, axis, if_pos rfl]; ring

def Sep (δ : ℝ) (p q : V × Test) : Prop :=
  ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, δ ≤ ‖x - y‖

/-- The supports follow each other in time with gaps `δ`. -/
def Gap (δ : ℝ) (w : Word V) : Prop := w.Pairwise fun p q => ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, y 3 + δ ≤ x 3

theorem Gap.mono {δ δ' : ℝ} (h : δ' ≤ δ) {w : Word V} (hw : Gap δ w) : Gap δ' w :=
  hw.imp fun hpq x hx y hy => by linarith [hpq x hx y hy]

theorem Gap.sep {δ : ℝ} {w : Word V} (hw : Gap δ w) : w.Pairwise (Sep δ) := hw.imp fun hpq x hx y hy => by
  have h1 := hpq x hx y hy
  have h2 : |(x - y) 3| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 3
  rw [PiLp.sub_apply] at h2
  linarith [le_abs_self (x 3 - y 3)]

theorem Gap.shift {δ : ℝ} {w : Word V} (hw : Gap δ w) (v : Space) : Gap δ (w.map (move v)) := by
  unfold Gap
  rw [List.pairwise_map]
  refine hw.imp fun hpq x hx y hy => ?_
  have := hpq _ (shift_supp hx) _ (shift_supp hy)
  rw [PiLp.sub_apply, PiLp.sub_apply] at this
  linarith

theorem Gap.ordered {δ : ℝ} (hδ : 0 < δ) {w : Word V} (hw : Gap δ w) (hc : ∀ p ∈ w, HasCompactSupport p.2) : Decreasing w :=
  ⟨hc, hw.imp fun hpq x hx y hy => by linarith [hpq x hx y hy]⟩

theorem pair_gap {X Y : Set Space} (hX : IsCompact X) (hY : IsCompact Y) (h : ∀ x ∈ X, ∀ y ∈ Y, y 3 < x 3) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y ∈ Y, y 3 + δ ≤ x 3 := by
  rcases X.eq_empty_or_nonempty with rfl | nX
  · exact ⟨1, one_pos, by simp⟩
  rcases Y.eq_empty_or_nonempty with rfl | nY
  · exact ⟨1, one_pos, by simp⟩
  have c : Continuous fun x : Space => x 3 := by fun_prop
  obtain ⟨x, hx, mx⟩ := hX.exists_isMinOn nX c.continuousOn
  obtain ⟨y, hy, my⟩ := hY.exists_isMaxOn nY c.continuousOn
  refine ⟨x 3 - y 3, sub_pos.2 (h x hx y hy), fun x' hx' y' hy' => ?_⟩
  have h1 : x 3 ≤ x' 3 := mx hx'
  have h2 : y' 3 ≤ y 3 := my hy'
  linarith

theorem exists_gap : ∀ {w : Word V}, Decreasing w → ∃ δ : ℝ, 0 < δ ∧ Gap δ w := by
  intro w
  induction w with
  | nil => exact fun _ => ⟨1, one_pos, List.Pairwise.nil⟩
  | cons p w ih =>
    intro h
    have h2 := List.pairwise_cons.1 h.2
    obtain ⟨δ, h0, h1⟩ := ih ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), h2.2⟩
    have hp := h.1 p List.mem_cons_self
    have key : ∀ v : Word V, (∀ q ∈ v, HasCompactSupport q.2) → (∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, y 3 < x 3) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, y 3 + δ ≤ x 3 := by
      intro v
      induction v with
      | nil => exact fun _ _ => ⟨1, one_pos, by simp⟩
      | cons q v ih =>
        intro c1 c2
        obtain ⟨a, a0, a1⟩ := ih (fun q hq => c1 q (List.mem_cons_of_mem _ hq)) fun q hq => c2 q (List.mem_cons_of_mem _ hq)
        obtain ⟨b, b0, b1⟩ := pair_gap hp (c1 q List.mem_cons_self) (c2 q List.mem_cons_self)
        refine ⟨min a b, lt_min a0 b0, fun r hr x hx y hy => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · linarith [b1 x hx y hy, min_le_right a b]
        · linarith [a1 r hr x hx y hy, min_le_left a b]
    obtain ⟨a, a0, a1⟩ := key w (fun q hq => h.1 q (List.mem_cons_of_mem _ hq)) h2.1
    refine ⟨min a δ, lt_min a0 h0, List.pairwise_cons.2 ⟨fun q hq x hx y hy => ?_, h1.mono (min_le_right _ _)⟩⟩
    linarith [a1 q hq x hx y hy, min_le_left a δ]

theorem decreasing_move {w : Word V} (hw : Decreasing w) (a : Space) :
    Decreasing (w.map (move a)) := by
  obtain ⟨δ,hδ,h⟩ := exists_gap hw
  refine (h.shift a).ordered hδ fun p hp => ?_
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact compact_shift (hw.1 _ hq) _

theorem val_move [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    (h : ValueLaws o G) {w : Word V} (hw : Decreasing w) (a : Space) :
    value G (w.map (move a)) = value G w := by
  apply h.translation a _ _ hw
  clear hw
  induction w with
  | nil => exact .nil
  | cons p w ih =>
    exact .cons ⟨rfl, fun x => by change p.2 (x + a - a) = _; rw [add_sub_cancel_right]⟩ ih

end Chain
end
end TargetReconstruction.Periodic

