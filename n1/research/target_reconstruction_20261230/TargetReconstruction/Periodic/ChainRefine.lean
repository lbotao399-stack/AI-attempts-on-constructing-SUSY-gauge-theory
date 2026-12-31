import TargetReconstruction.Periodic.ChainPlanes

/-! # Splitting the fields of the two outer words -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

variable {I : Type}

/-- A bound by a constant times the prescribed function. -/
def Bd (X : I → ℝ) (F : I → ℂ) : Prop := ∃ B : ℝ, ∀ k, ‖F k‖ ≤ B * X k

theorem Bd.zero (X : I → ℝ) {F : I → ℂ} (h : ∀ k, F k = 0) : Bd X F := ⟨0, fun k => by rw [h k, norm_zero, zero_mul]⟩

theorem Bd.comb {X : I → ℝ} {F₁ F₂ F₃ : I → ℂ} (h₁ : Bd X F₁) (h₂ : Bd X F₂) (c : ℂ) (h : ∀ k, F₃ k = c * F₁ k + F₂ k) : Bd X F₃ := by
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  refine ⟨‖c‖ * B₁ + B₂, fun k => ?_⟩
  rw [h k]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_left (h₁ k) (norm_nonneg c)
  linarith [h₂ k]

/-- A property of words that can be checked for simple fields in one slot can be checked for words of simple fields. -/
theorem refine_word (Pr : Word V → Prop) (El : V × Test → Prop)
    (slot : ∀ u p v, (∀ p', El p' → tsupport p'.2 ⊆ tsupport p.2 → Pr (u ++ p' :: v)) → Pr (u ++ p :: v)) :
    ∀ w pre, (∀ w', List.Forall₂ (fun p p' => El p' ∧ tsupport p'.2 ⊆ tsupport p.2) w w' → Pr (pre ++ w')) → Pr (pre ++ w) := by
  intro w
  induction w with
  | nil => exact fun pre h => h [] List.Forall₂.nil
  | cons p w ih =>
    intro pre h
    refine slot pre p w fun p' h1 h2 => ?_
    have := ih (pre ++ [p']) fun w' hw' => by
      have := h (p' :: w') (List.Forall₂.cons ⟨h1, h2⟩ hw')
      simpa using this
    simpa using this

/-- One field may be replaced by a field with smaller support. -/
theorem ordered_slot {u v : Word V} {p p' : V × Test} (h : Decreasing (u ++ p :: v)) (hp : tsupport p'.2 ⊆ tsupport p.2) : Decreasing (u ++ p' :: v) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact h.1 q (List.mem_append_left _ hq)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact (h.1 p (by simp)).isCompact.of_isClosed_subset (isClosed_tsupport _) hp
      · exact h.1 q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  · have := h.2
    rw [List.pairwise_append, List.pairwise_cons] at this ⊢
    refine ⟨this.1, ⟨fun q hq x hx => this.2.1.1 q hq x (hp hx), this.2.1.2⟩, fun r hr q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact fun x hx y hy => this.2.2 r hr p List.mem_cons_self x hx y (hp hy)
    · exact this.2.2 r hr q (List.mem_cons_of_mem _ hq)

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

theorem val_zero_test (s : ValueLaws o G) {u v : Word V} {z : V}
    (h : Decreasing (u ++ (z, 0) :: v)) : value G (u ++ (z, 0) :: v) = 0 := by
  have := s.linear_test u v 1 z 0 0 h h
  rw [one_smul, zero_add, one_mul] at this
  exact left_eq_add.mp this

theorem shift_sub (v : Space) {g g' : Test} (h : tsupport g ⊆ tsupport g') : tsupport (shift v g) ⊆ tsupport (shift v g') := fun x hx => by
  have h1 := h (shift_supp hx)
  have e : shift (-v) (shift v g') = g' := SchwartzMap.ext fun x => by show g' (x - -v - v) = g' x; rw [sub_neg_eq_add, add_sub_cancel_right]
  rw [← e] at h1
  have := shift_supp h1
  rwa [sub_neg_eq_add, sub_add_cancel] at this

omit [AddCommGroup V] [Module ℂ V] in
theorem slot_ordered {a b : I → Word V} {t : I → Space} {Z : V} {f : Test} (ho : ∀ k, Decreasing (a k ++ move (t k) (Z, f) :: b k))
    (W : V) {g : Test} (hg : tsupport g ⊆ tsupport f) (k : I) : Decreasing (a k ++ move (t k) (W, g) :: b k) :=
  ordered_slot (ho k) (shift_sub (t k) hg)

theorem tsupport_sum {f g h : Test} (hg : tsupport g ⊆ tsupport f) (hh : tsupport h ⊆ tsupport f) : tsupport ((g + h : Test) : Space → ℂ) ⊆ tsupport f :=
  closure_minimal (fun x hx => by
    by_contra hn
    have a1 := image_eq_zero_of_notMem_tsupport fun h => hn (hg h)
    have a2 := image_eq_zero_of_notMem_tsupport fun h => hn (hh h)
    exact hx (by rw [_root_.add_apply, a1, a2, add_zero])) (isClosed_tsupport _)

theorem slot_test_add (s : ValueLaws o G) {a b : I → Word V} {t : I → Space} {Z W : V} {f : Test} (ho : ∀ k, Decreasing (a k ++ move (t k) (Z, f) :: b k))
    {g g' : Test} (hg : tsupport g ⊆ tsupport f) (hg' : tsupport g' ⊆ tsupport f) (k : I) :
    value G (a k ++ move (t k) (W, g + g') :: b k) = 1 * value G (a k ++ move (t k) (W, g) :: b k) + value G (a k ++ move (t k) (W, g') :: b k) := by
  have e : move (t k) (W, g + g') = (W, shift (t k) g + shift (t k) g') := Prod.ext rfl (SchwartzMap.ext fun x => rfl)
  have o1 : Decreasing (a k ++ (W, shift (t k) g) :: b k) := slot_ordered ho W hg k
  have o2 : Decreasing (a k ++ (W, shift (t k) g') :: b k) := slot_ordered ho W hg' k
  rw [e]
  simpa only [one_smul] using! s.linear_test _ _ 1 _ _ _ o1 o2

variable {X : I → ℝ}

theorem slot_sum (s : ValueLaws o G) {a b : I → Word V} {t : I → Space} {Z W : V} {f : Test} (ho : ∀ k, Decreasing (a k ++ move (t k) (Z, f) :: b k))
    {ι : Type} [DecidableEq ι] (g : ι → Test) (hs : ∀ i, tsupport (g i) ⊆ tsupport f) (H : ∀ i, Bd X fun k => value G (a k ++ move (t k) (W, g i) :: b k))
    (J : Finset ι) : tsupport ((∑ i ∈ J, g i : Test) : Space → ℂ) ⊆ tsupport f ∧ Bd X fun k => value G (a k ++ move (t k) (W, ∑ i ∈ J, g i) :: b k) := by
  induction J using Finset.induction_on with
  | empty =>
    have z : tsupport ((0 : Test) : Space → ℂ) ⊆ tsupport f := by
      have : ((0 : Test) : Space → ℂ) = fun _ => 0 := rfl
      rw [this]; unfold tsupport; simp
    rw [Finset.sum_empty]
    refine ⟨z, Bd.zero X fun k => ?_⟩
    have e0 : move (t k) (W, (0 : Test)) = (W, 0) := Prod.ext rfl (SchwartzMap.ext fun x => rfl)
    have := slot_ordered ho W z k
    rw [e0] at this ⊢
    exact val_zero_test s this
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨tsupport_sum (hs i) ih.1, (H i).comb ih.2 1 (slot_test_add s ho (hs i) ih.1)⟩

/-- Split one field, allowing its translation to vary with the index. -/
theorem slot_le (s : ValueLaws o G) (splitNode : SplitNode) {ρ : ℝ} (hρ : 0 < ρ)
    {a b : I → Word V} {t : I → Space} {z : V} {f : Test} (hf : HasCompactSupport f)
    (ho : ∀ k, Decreasing (a k ++ move (t k) (z, f) :: b k))
    (H : ∀ g : Test, tsupport g ⊆ tsupport f → Near ρ (z, g) →
      Bd X fun k => value G (a k ++ move (t k) (z, g) :: b k)) :
    Bd X fun k => value G (a k ++ move (t k) (z, f) :: b k) := by
  obtain ⟨_, _, _, _, hsp⟩ := splitNode 0
  obtain ⟨_, c, g, e, hs, -⟩ := hsp f hf (min ρ 1) (lt_min hρ one_pos) (min_le_right _ _)
  have := (slot_sum s ho (W := z) g (fun i => (hs i).1)
    (fun i => H (g i) (hs i).1 ⟨c i, fun x hx μ => ((hs i).2 x hx μ).trans (min_le_left _ _)⟩) Finset.univ).2
  rwa [← e] at this

def Above (u : Word V) : Prop := ∀ p ∈ u, ∀ x ∈ tsupport p.2, 0 < x 3
def Below (u : Word V) : Prop := ∀ p ∈ u, ∀ x ∈ tsupport p.2, x 3 < 0

/-- It suffices to prove the uniform bound with small supports at both ends. -/
theorem refine_outer (s : ValueLaws o G) (sp : SplitNode) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (mid : I → Word V) (t : I → ℝ)
    (ord : ∀ u v : Word V, Decreasing (u ++ v) → Above u → Below v →
      ∀ k, Decreasing (u ++ mid k ++ back (t k) v))
    (H : ∀ u v : Word V, (u ++ v).length = n → Decreasing (u ++ v) → Above u → Below v →
      (∀ p ∈ u ++ v, Near ρ p) → Bd X fun k => value G (u ++ mid k ++ back (t k) v))
    {u v : Word V} (hn : (u ++ v).length = n) (huv : Decreasing (u ++ v)) (hu : Above u)
    (hv : Below v) : Bd X fun k => value G (u ++ mid k ++ back (t k) v) := by
  let T : Word V → Word V → Prop := fun u v => (u ++ v).length = n → Decreasing (u ++ v) →
    Above u → Below v → Bd X fun k => value G (u ++ mid k ++ back (t k) v)
  let El : V × Test → Prop := Near ρ
  have slot_mem : ∀ {R : V × Test → Prop} {a b : Word V} {p p' : V × Test}, (∀ q ∈ a ++ p :: b, R q) → R p' → ∀ q ∈ a ++ p' :: b, R q := by
    intro R a b p p' h hp q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h q (List.mem_append_left _ hq)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact h q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  have all : ∀ {w w' : Word V}, List.Forall₂ (fun p p' => El p' ∧ tsupport p'.2 ⊆ tsupport p.2) w w' → ∀ p ∈ w', El p := by
    intro w w' h
    induction h with
    | nil => simp
    | cons h _ ih => exact fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h.1) (ih q)
  -- the left word
  refine refine_word (fun u => T u v) El ?_ u [] (fun u' hu' => ?_) hn huv hu hv
  · intro a p b h hn ho h1 h2
    have := slot_le s (X := X) sp hρ (a := fun _ => a) (b := fun k => b ++ mid k ++ back (t k) v) (t := fun _ => 0) (z := p.1) (f := p.2)
      (ho.1 p (by simp)) (fun k => by rw [move_zero]; simpa using ord _ _ ho h1 h2 k) fun g₀ hg₀ near => by
        have := h (p.1, g₀) near hg₀ (by simpa using hn) (by
          have := ordered_slot (u := a) (v := b ++ v) (p := p) (p' := (p.1, g₀)) (by simpa using ho) hg₀
          simpa using this) (slot_mem h1 fun x hx => h1 p (by simp) x (hg₀ hx)) h2
        simp only [move_zero]
        simpa using this
    simp only [move_zero] at this
    simpa using this
  -- the right word
  · refine refine_word (fun v => T u' v) El ?_ v [] fun v' hv' => ?_
    · intro a p b h hn ho h1 h2
      have := slot_le s (X := X) sp hρ (a := fun k => u' ++ mid k ++ back (t k) a) (b := fun k => back (t k) b)
        (t := fun k => -(t k) • e₃) (z := p.1) (f := p.2) (ho.1 p (by simp))
        (fun k => by have := ord _ _ ho h1 h2 k; simpa [back, move] using this) fun g₀ hg₀ near => by
          have := h (p.1, g₀) near hg₀ (by simpa using hn) (by
            have := ordered_slot (u := u' ++ a) (v := b) (p := p) (p' := (p.1, g₀)) (by simpa using ho) hg₀
            simpa using this) h1 (slot_mem h2 fun x hx => h2 p (by simp) x (hg₀ hx))
          simpa [back, move] using this
      simpa [back, move] using this
    · intro hn ho h1 h2
      refine H u' v' hn ho h1 h2 fun p hp => ?_
      exact (List.mem_append.mp hp).elim (all hu' p) (all hv' p)

end Chain
end
end TargetReconstruction.Periodic

