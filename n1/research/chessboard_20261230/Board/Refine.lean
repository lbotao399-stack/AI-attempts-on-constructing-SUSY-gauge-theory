import Board.Chain
import Board.Split

/-!
# From small supports to all words

Each word is a sum of words with labels of the notes and small supports. So the bound of a chain holds between all words (`chain_le`), with another
constant and the same rate of growth.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

/-- Growth at most like `Xᵏ`. -/
def Bd (X : ℝ) (F : ℕ → ℂ) : Prop := ∃ B : ℝ, ∀ k, ‖F k‖ ≤ B * X ^ k

theorem Bd.zero (X : ℝ) {F : ℕ → ℂ} (h : ∀ k, F k = 0) : Bd X F := ⟨0, fun k => by rw [h k, norm_zero, zero_mul]⟩

theorem Bd.comb {X : ℝ} {F₁ F₂ F₃ : ℕ → ℂ} (h₁ : Bd X F₁) (h₂ : Bd X F₂) (c : ℂ) (h : ∀ k, F₃ k = c * F₁ k + F₂ k) : Bd X F₃ := by
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  refine ⟨‖c‖ * B₁ + B₂, fun k => ?_⟩
  rw [h k]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_left (h₁ k) (norm_nonneg c)
  linarith [h₂ k]

/-- A property of words that can be checked for simple fields in one slot can be checked for words of simple fields. -/
theorem refine_word (Pr : Wd → Prop) (El : Mark → Prop)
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

theorem field_add_right {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (V : Label) (f g : Test) :
    R.field i N V (f + g) = R.field i N V f + R.field i N V g := by
  simp only [Compact.field_eq, Compact.smear_add_right, Compact.expect_add _ _ (Compact.good_smear R i N V f) (Compact.good_smear R i N V g), map_add]
  funext U; simp only [Pi.add_apply, Pi.sub_apply]; abel

section slot
variable {P : Programme} (s : Selection P.R) {X : ℝ}

theorem val_zero_test {u v : Wd} {V : Label} (h : Ordered (u ++ (V, 0) :: v)) : val s.S (u ++ (V, 0) :: v) = 0 := by
  have := val_slot s (c := 1) h h h fun i N => by
    have : P.R.field i N V 0 = 0 := by have := Compact.field_smul_right P.R i N (0 : ℂ) V 0; rwa [zero_smul, zero_smul] at this
    simp only [this, smul_zero, add_zero]
  rw [one_mul] at this
  exact left_eq_add.1 this

theorem val_zero_label {u v : Wd} {f : Test} (h : Ordered (u ++ ((0 : Label), f) :: v)) : val s.S (u ++ ((0 : Label), f) :: v) = 0 := by
  have := val_label s (V := 0) (W := 0) 1 h
  rw [smul_zero, zero_add, one_mul] at this
  exact left_eq_add.1 this

theorem shift_sub (v : E4) {g g' : Test} (h : tsupport g ⊆ tsupport g') : tsupport (shiftT v g) ⊆ tsupport (shiftT v g') := fun x hx => by
  have h1 := h (shiftT_supp hx)
  have e : shiftT (-v) (shiftT v g') = g' := SchwartzMap.ext fun x => by show g' (x - -v - v) = g' x; rw [sub_neg_eq_add, add_sub_cancel_right]
  rw [← e] at h1
  have := shiftT_supp h1
  rwa [sub_neg_eq_add, sub_add_cancel] at this

theorem slot_ordered {a b : ℕ → Wd} {t : ℕ → E4} {V : Label} {f : Test} (ho : ∀ k, Ordered (a k ++ shiftM (t k) (V, f) :: b k))
    (W : Label) {g : Test} (hg : tsupport g ⊆ tsupport f) (k : ℕ) : Ordered (a k ++ shiftM (t k) (W, g) :: b k) :=
  ordered_slot (ho k) (shift_sub (t k) hg)

theorem tsupport_sum {f g h : Test} (hg : tsupport g ⊆ tsupport f) (hh : tsupport h ⊆ tsupport f) : tsupport ((g + h : Test) : E4 → ℂ) ⊆ tsupport f :=
  closure_minimal (fun x hx => by
    by_contra hn
    have a1 := image_eq_zero_of_nmem_tsupport fun h => hn (hg h)
    have a2 := image_eq_zero_of_nmem_tsupport fun h => hn (hh h)
    exact hx (by rw [SchwartzMap.add_apply, a1, a2, add_zero])) (isClosed_tsupport _)

theorem slot_test_add {a b : ℕ → Wd} {t : ℕ → E4} {V W : Label} {f : Test} (ho : ∀ k, Ordered (a k ++ shiftM (t k) (V, f) :: b k))
    {g g' : Test} (hg : tsupport g ⊆ tsupport f) (hg' : tsupport g' ⊆ tsupport f) (k : ℕ) :
    val s.S (a k ++ shiftM (t k) (W, g + g') :: b k) = 1 * val s.S (a k ++ shiftM (t k) (W, g) :: b k) + val s.S (a k ++ shiftM (t k) (W, g') :: b k) := by
  have e : shiftM (t k) (W, g + g') = (W, shiftT (t k) g + shiftT (t k) g') := Prod.ext rfl (SchwartzMap.ext fun x => rfl)
  have o1 : Ordered (a k ++ (W, shiftT (t k) g) :: b k) := slot_ordered ho W hg k
  have o2 : Ordered (a k ++ (W, shiftT (t k) g') :: b k) := slot_ordered ho W hg' k
  have o3 := slot_ordered ho W (tsupport_sum hg hg') k
  rw [e] at o3 ⊢
  refine val_slot s o1 o2 o3 fun i N => ?_
  rw [one_smul]; exact field_add_right P.R i N W _ _

theorem slot_sum {a b : ℕ → Wd} {t : ℕ → E4} {V W : Label} {f : Test} (ho : ∀ k, Ordered (a k ++ shiftM (t k) (V, f) :: b k))
    {ι : Type} [DecidableEq ι] (g : ι → Test) (hs : ∀ i, tsupport (g i) ⊆ tsupport f) (H : ∀ i, Bd X fun k => val s.S (a k ++ shiftM (t k) (W, g i) :: b k))
    (I : Finset ι) : tsupport ((∑ i ∈ I, g i : Test) : E4 → ℂ) ⊆ tsupport f ∧ Bd X fun k => val s.S (a k ++ shiftM (t k) (W, ∑ i ∈ I, g i) :: b k) := by
  induction I using Finset.induction_on with
  | empty =>
    have z : tsupport ((0 : Test) : E4 → ℂ) ⊆ tsupport f := by
      have : ((0 : Test) : E4 → ℂ) = fun _ => 0 := rfl
      rw [this]; unfold tsupport; simp
    rw [Finset.sum_empty]
    refine ⟨z, Bd.zero X fun k => ?_⟩
    have e0 : shiftM (t k) (W, (0 : Test)) = (W, 0) := Prod.ext rfl (SchwartzMap.ext fun x => rfl)
    have := slot_ordered ho W z k
    rw [e0] at this ⊢
    exact val_zero_test s this
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨tsupport_sum (hs i) ih.1, (H i).comb ih.2 1 (slot_test_add s ho (hs i) ih.1)⟩

theorem slot_label {a b : ℕ → Wd} {t : ℕ → E4} {V : Label} {f : Test} (ho : ∀ k, Ordered (a k ++ shiftM (t k) (V, f) :: b k)) {G : Set Label}
    (H : ∀ W ∈ G, Bd X fun k => val s.S (a k ++ shiftM (t k) (W, f) :: b k)) :
    ∀ V ∈ Submodule.span ℂ G, Bd X fun k => val s.S (a k ++ shiftM (t k) (V, f) :: b k) := by
  have o : ∀ W k, Ordered (a k ++ (W, shiftT (t k) f) :: b k) := fun W k => slot_ordered ho W subset_rfl k
  intro V hV
  induction hV using Submodule.span_induction with
  | mem V hV => exact H V hV
  | zero => exact Bd.zero X fun k => val_zero_label s (o 0 k)
  | add V V' _ _ i1 i2 =>
    refine i1.comb i2 1 fun k => ?_
    have := val_label s (V := V) (W := V') 1 (o V k)
    rw [one_smul] at this; exact this
  | smul c V _ i1 =>
    refine i1.comb (Bd.zero X fun k => val_zero_label s (o 0 k)) c fun k => ?_
    have := val_label s (V := V) (W := 0) c (o V k)
    rw [add_zero] at this; exact this

/-- One slot. -/
theorem slot_le {G : Set Label} (hG : Submodule.span ℂ G = ⊤) {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ → Wd} {t : ℕ → E4} {V : Label} {f : Test}
    (hf : HasCompactSupport f) (ho : ∀ k, Ordered (a k ++ shiftM (t k) (V, f) :: b k))
    (H : ∀ W ∈ G, ∀ g : Test, tsupport g ⊆ tsupport f → Near ρ (W, g) → Bd X fun k => val s.S (a k ++ shiftM (t k) (W, g) :: b k)) :
    Bd X fun k => val s.S (a k ++ shiftM (t k) (V, f) :: b k) := by
  classical
  refine slot_label s ho (G := G) (fun W hW => ?_) V (by rw [hG]; trivial)
  obtain ⟨_, _, hsp⟩ := exists_split 0
  obtain ⟨J, c, g, -, e, hs, -⟩ := hsp f hf (min ρ 1) (lt_min hρ one_pos) (min_le_right _ _)
  have := (slot_sum s ho (W := W) g (fun i => (hs i).1) (fun i => H W hW (g i) (hs i).1 ⟨c i, fun x hx μ => ((hs i).2 x hx μ).trans (min_le_left _ _)⟩) J).2
  rwa [← e] at this

/-- Simple fields around a chain are enough. -/
theorem chain_refine {G : Set Label} (hG : Submodule.span ℂ G = ⊤) {e : ℝ} (he : 0 < e) {W W' : Label} {g : Test} {c : E4}
    (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - c μ| ≤ e / 4) (hb : c 0 = 0) (hc : HasCompactSupport g) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (H : ∀ u v : Wd, (u ++ v).length = n → Ordered (u ++ v) → (∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) → (∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) →
      (∀ p ∈ u ++ v, p.1 ∈ G) → (∀ p ∈ u ++ v, Near ρ p) → Bd X fun k => val s.S (u ++ slabs e W W' g k ++ later (2 * k * e) v))
    {u v : Wd} (hn : (u ++ v).length = n) (huv : Ordered (u ++ v)) (hu : ∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0)
    (hv : ∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) : Bd X fun k => val s.S (u ++ slabs e W W' g k ++ later (2 * k * e) v) := by
  have ord : ∀ u v : Wd, Ordered (u ++ v) → (∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) → (∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) →
      ∀ k : ℕ, Ordered (u ++ slabs e W W' g k ++ later (2 * k * e) v) := by
    intro u v huv hu hv k
    obtain ⟨δ, h0, h1⟩ := exists_gap huv
    refine (chain_gap (W := W) (W' := W') he hg hb (min_le_left _ _) (h1.mono (min_le_right (e / 4) δ)) hu hv k).ordered (lt_min (by linarith) h0) fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact huv.1 p (List.mem_append_left _ hp)
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact slab_compact hc j
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact compact_shift (huv.1 r (List.mem_append_right _ hr)) _
  let T : Wd → Wd → Prop := fun u v => (u ++ v).length = n → Ordered (u ++ v) → (∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) →
    (∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) → Bd X fun k => val s.S (u ++ slabs e W W' g k ++ later (2 * k * e) v)
  let El : Mark → Prop := fun p => p.1 ∈ G ∧ Near ρ p
  have slot_mem : ∀ {R : Mark → Prop} {a b : Wd} {p p' : Mark}, (∀ q ∈ a ++ p :: b, R q) → R p' → ∀ q ∈ a ++ p' :: b, R q := by
    intro R a b p p' h hp q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h q (List.mem_append_left _ hq)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact h q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  have all : ∀ {w w' : Wd}, List.Forall₂ (fun p p' => El p' ∧ tsupport p'.2 ⊆ tsupport p.2) w w' → ∀ p ∈ w', El p := by
    intro w w' h
    induction h with
    | nil => simp
    | cons h _ ih => exact fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h.1) (ih q)
  -- the left word
  refine refine_word (fun u => T u v) El ?_ u [] (fun u' hu' => ?_) hn huv hu hv
  · intro a p b h hn ho h1 h2
    have := slot_le s (X := X) hG hρ (a := fun _ => a) (b := fun k => b ++ slabs e W W' g k ++ later (2 * k * e) v) (t := fun _ => 0) (V := p.1) (f := p.2)
      (ho.1 p (by simp)) (fun k => by rw [shiftM_zero]; simpa using ord _ _ ho h1 h2 k) fun W₀ hW₀ g₀ hg₀ near => by
        have := h (W₀, g₀) ⟨hW₀, near⟩ hg₀ (by simpa using hn) (by
          have := ordered_slot (u := a) (v := b ++ v) (p := p) (p' := (W₀, g₀)) (by simpa using ho) hg₀
          simpa using this) (slot_mem h1 fun x hx => h1 p (by simp) x (hg₀ hx)) h2
        simp only [shiftM_zero]
        simpa using this
    simp only [shiftM_zero] at this
    simpa using this
  -- the right word
  · refine refine_word (fun v => T u' v) El ?_ v [] fun v' hv' => ?_
    · intro a p b h hn ho h1 h2
      have := slot_le s (X := X) hG hρ (a := fun k => u' ++ slabs e W W' g k ++ later (2 * k * e) a) (b := fun k => later (2 * k * e) b)
        (t := fun k => (2 * k * e) • e0) (V := p.1) (f := p.2) (ho.1 p (by simp))
        (fun k => by have := ord _ _ ho h1 h2 k; simpa [later] using this) fun W₀ hW₀ g₀ hg₀ near => by
          have := h (W₀, g₀) ⟨hW₀, near⟩ hg₀ (by simpa using hn) (by
            have := ordered_slot (u := u' ++ a) (v := b) (p := p) (p' := (W₀, g₀)) (by simpa using ho) hg₀
            simpa using this) h1 (slot_mem h2 fun x hx => h2 p (by simp) x (hg₀ hx))
          simpa [later] using this
      simpa [later] using this
    · intro hn ho h1 h2
      refine H u' v' hn ho h1 h2 (fun p hp => ?_) fun p hp => ?_
      · exact ((List.mem_append.1 hp).elim (all hu' p) (all hv' p)).1
      · exact ((List.mem_append.1 hp).elim (all hu' p) (all hv' p)).2

end slot
end Board
