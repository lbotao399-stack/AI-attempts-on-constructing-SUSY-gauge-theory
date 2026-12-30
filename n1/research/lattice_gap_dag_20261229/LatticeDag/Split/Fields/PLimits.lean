import LatticeDag.Split.Fields.ABound
import LatticeDag.PeriodicAlgebra
import LatticeDag.Xi

/-!
# `PeriodicLimits` from the two estimates
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit

variable {P : Programme}

/-- **Leaf, core.** The estimate of the notes for the periodic auxiliary functional, for tests with supports in fixed compact sets that are
pairwise disjoint on the torus. It has the same form as the estimate for A: at each period of A one constant for all tests from some cutoff on, and one
constant for all periods in the limit of the cutoff. A constant may depend on the compact sets and the labels.
[MG gap_periodic_functional_dec27.md §3, l.246-257, with l.253-255 and l.299-301 for the order of the limits; used for §1, assertion 1, l.77-79] -/
def PeriodicEstimate (X : Auxiliary P) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) →
    (∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → SepP X.d (List.ofFn f)) →
    ∃ (A : ℝ) (t : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
      (∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop,
        ‖X.corr i N (List.ofFn fun j => (V j, f j))‖ ≤ A * ∏ j, t.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + η) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) →
        ‖X.corr i N (List.ofFn fun j => (V j, f j))‖ ≤ C * ∏ j, t.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

/-- The simpler form, with one constant for all periods and a cutoff that depends on the period but not on the tests, is sufficient. -/
theorem estimate_of_uniform {X : Auxiliary P} (h : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) →
    (∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → SepP X.d (List.ofFn f)) →
    ∃ (C : ℝ) (t : Finset (ℕ × ℕ)), ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) →
      ‖X.corr i N (List.ofFn fun j => (V j, f j))‖ ≤ C * ∏ j, t.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) : PeriodicEstimate X := by
  intro k V K hK hS
  obtain ⟨C, t, h⟩ := h k V K hK hS
  have h' : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) →
      ‖X.corr i N (List.ofFn fun j => (V j, f j))‖ ≤ max C 0 * ∏ j, t.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) :=
    h.mono fun i hi => hi.mono fun N hN f hf => (hN f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (semi_nonneg _ _))
  exact ⟨max C 0, t, le_max_right _ _, h'.mono fun i hi => ⟨fun f hf η hη => hi.mono fun N hN => (hN f hf).trans (by linarith), max C 0,
    le_max_right _ _, hi⟩⟩

theorem ofFn_update {α : Type*} {k : ℕ} (g : Fin k → α) (a : Fin k) (x : α) :
    List.ofFn (update g a x) = (List.ofFn g).take a ++ x :: (List.ofFn g).drop (a + 1) := by
  refine List.ext_getElem (by simp; omega) fun n h1 h2 => ?_
  rw [List.getElem_ofFn]
  rcases lt_trichotomy n a with h | h | h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn, update_of_ne (by intro e; simp [← e] at h)]
  · subst h; simp
  · rw [List.getElem_append_right (by simp; omega), update_of_ne (by intro e; simp [← e] at h)]
    obtain ⟨m, rfl⟩ : ∃ m, n = a + 1 + m := ⟨n - (a + 1), by omega⟩
    have hk : min (a : ℕ) k = a := by omega
    simp [hk, show (a : ℕ) + 1 + m - a = m + 1 by omega, List.getElem_drop]

/-- The words of P. -/
def famP (X : Auxiliary P) : Fam := fun i N _ V f => X.corr i N (List.ofFn fun j => (V j, f j))

theorem famP_split (X : Auxiliary P) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) : ∃ l₁ l₂ : Word Label,
    (∀ x, famP X i N k (update V a x) f = X.corr i N (l₁ ++ (x, f a) :: l₂)) ∧
      ∀ x, famP X i N k V (update f a x) = X.corr i N (l₁ ++ (V a, x) :: l₂) := by
  refine ⟨(List.ofFn fun j => (V j, f j)).take a, (List.ofFn fun j => (V j, f j)).drop (a + 1), fun x => ?_, fun x => ?_⟩
  all_goals
    rw [← ofFn_update, famP]
    congr 2
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [update_of_ne e]

theorem corr_zero_label (X : Auxiliary P) (i N : ℕ) (l₁ l₂ : Word Label) (f : Test) : X.corr i N (l₁ ++ (0, f) :: l₂) = 0 := by
  have := Periodic.corr_label (X := X) i N l₁ l₂ 0 0 1 f
  rw [smul_zero, add_zero, one_mul] at this
  exact (add_eq_left (a := X.corr i N (l₁ ++ (0, f) :: l₂))).1 this.symm

theorem corr_zero_test (X : Auxiliary P) (i N : ℕ) (l₁ l₂ : Word Label) (V : Label) : X.corr i N (l₁ ++ (V, 0) :: l₂) = 0 := by
  have := Periodic.corr_test (X := X) i N l₁ l₂ V 1 0 0
  rw [smul_zero, add_zero, one_mul] at this
  exact (add_eq_left (a := X.corr i N (l₁ ++ (V, 0) :: l₂))).1 this.symm

theorem multiP (X : Auxiliary P) : Multi (famP X) where
  addL i N k V f a x y := by
    obtain ⟨l₁, l₂, h, -⟩ := famP_split X i N V f a
    have := Periodic.corr_label (X := X) i N l₁ l₂ x y 1 (f a)
    rwa [one_smul, one_mul, ← h, ← h, ← h] at this
  smulL i N k V f a c x := by
    obtain ⟨l₁, l₂, h, -⟩ := famP_split X i N V f a
    have := Periodic.corr_label (X := X) i N l₁ l₂ x 0 c (f a)
    rwa [add_zero, corr_zero_label, add_zero, ← h, ← h] at this
  addR i N k V f a x y := by
    obtain ⟨l₁, l₂, -, h⟩ := famP_split X i N V f a
    have := Periodic.corr_test (X := X) i N l₁ l₂ (V a) 1 x y
    rwa [one_smul, one_mul, ← h, ← h, ← h] at this
  smulR i N k V f a c x := by
    obtain ⟨l₁, l₂, -, h⟩ := famP_split X i N V f a
    have := Periodic.corr_test (X := X) i N l₁ l₂ (V a) c x 0
    rwa [add_zero, corr_zero_test, add_zero, ← h, ← h] at this

theorem IterLim.sub {F : ℕ → ℕ → ℂ} {c : ℂ} (h : IterLim F c) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) :
    IterLim (fun i N => F (q i) (e N)) c := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨fun i => b (q i), (hq.tendsto_atTop.eventually h1).mono fun i hi => hi.comp he.tendsto_atTop, h2.comp hq.tendsto_atTop⟩

theorem isOpen_apart {d : ℝ} (hd : 0 < d) : IsOpen {p : E4 × E4 | Apart d p.1 p.2} := by
  have : {p : E4 × E4 | Apart d p.1 p.2}ᶜ = ⋂ μ : Fin 4, (fun p : E4 × E4 => (p.1 μ - p.2 μ) / d) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Apart, not_forall, not_exists, not_not, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨k, hk⟩ μ
      exact ⟨k μ, by rw [hk μ]; field_simp⟩
    · intro h
      choose k hk using h
      exact ⟨k, fun μ => by rw [hk μ]; field_simp⟩
  rw [← isClosed_compl_iff, this]
  refine isClosed_iInter fun μ => Int.isClosedEmbedding_coe_real.isClosed_range.preimage ?_
  fun_prop

theorem isOpen_cube (d : ℝ) : IsOpen (cube d) := by
  have : cube d = ⋂ μ : Fin 4, {x : E4 | |x μ| < d} := by ext x; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun μ => isOpen_lt (by fun_prop) continuous_const

theorem isOpen_ne : IsOpen {p : E4 × E4 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd

theorem sepP_ofFn {d : ℝ} {k : ℕ} (f : Fin k → Test) : SepP d (List.ofFn f) ↔ (∀ j, HasCompactSupport (f j)) ∧ (∀ j, tsupport (f j) ⊆ cube d) ∧
    ∀ i j, i < j → tsupport (f i) ×ˢ tsupport (f j) ⊆ {p : E4 × E4 | Apart d p.1 p.2} := by
  unfold SepP
  rw [List.pairwise_ofFn]
  simp only [List.forall_mem_ofFn_iff, forall_and, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  exact ⟨fun h p hp => h _ hp.1 _ hp.2, fun h x hx y hy => h (Set.mk_mem_prod hx hy)⟩

/-- The core leaf gives the abstract bound. -/
theorem boundP {X : Auxiliary P} (h : PeriodicEstimate X) {k : ℕ} (V : Fin k → Label) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j))
    (hO : ∀ j, K j ⊆ cube X.d) (hW : ∀ i j, i < j → K i ×ˢ K j ⊆ {p : E4 × E4 | Apart X.d p.1 p.2}) : Bound (famP X) V K := by
  exact h k V K hK fun f hf => (sepP_ofFn f).2 ⟨fun j => (hK j).of_isClosed_subset (isClosed_tsupport _) (hf j),
    fun j => (hf j).trans (hO j), fun i j l => (Set.prod_mono (hf i) (hf j)).trans (hW i j l)⟩

/-- **`PeriodicBound`** from the core leaf. -/
theorem periodicBound {X : Auxiliary P} (h : PeriodicEstimate X) : PeriodicBound X := by
  classical
  intro k V K hK hS
  obtain ⟨A, t, hA, h⟩ := h k V K hK hS
  refine ⟨A + 1, insert (0, 0) t, h.mono fun i hi f hf => ?_⟩
  have m : semi t f ≤ semi (insert (0, 0) t) f := semi_mono (Finset.subset_insert _ _) f
  by_cases z : ∃ j, f j = 0
  · obtain ⟨j, hj⟩ := z
    refine Eventually.of_forall fun N => ?_
    have h0 := (multiP X).smulR i N k V f j 0 0
    rw [zero_mul, zero_smul, ← hj, update_eq_self] at h0
    rw [show X.corr i N (List.ofFn fun j => (V j, f j)) = 0 from h0, norm_zero]
    exact mul_nonneg (by linarith) (semi_nonneg _ _)
  · have pos : 0 < semi (insert (0, 0) t) f := Finset.prod_pos fun j _ => by
      push_neg at z
      obtain ⟨x, hx⟩ : ∃ x, f j x ≠ 0 := by
        by_contra n; push_neg at n; exact z j (SchwartzMap.ext n)
      have h1 := (SchwartzMap.norm_le_seminorm ℂ (f j) x)
      have h2 : SchwartzMap.seminorm ℂ 0 0 (f j) ≤ (insert (0, 0) t).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) :=
        Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.mem_insert_self (0, 0) t) (f j)
      exact (norm_pos_iff.2 hx).trans_le (h1.trans h2)
    filter_upwards [hi.1 f hf _ pos] with N hN
    refine hN.trans ?_
    have := mul_le_mul_of_nonneg_left m hA
    simp only [semi] at this ⊢
    linarith

/-- **`PeriodicLimits`** from the leaves of `Bounds.lean` and the core leaf for P. The premise on the vacuum energy is not used. -/
theorem converges {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Leaves P.R z D) {X : Auxiliary P} (hP : PeriodicEstimate X)
    (s : Selection P.R) : ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ Converges X s q e := by
  have m : ∀ {Λ : Fam} (_ : Multi Λ) (p c : ℕ → ℕ), Multi fun i N => Λ (p i) (c N) := fun h p c =>
    ⟨fun _ _ => h.addL _ _, fun _ _ => h.smulL _ _, fun _ _ => h.addR _ _, fun _ _ => h.smulR _ _⟩
  obtain ⟨q, e, hq, he, h⟩ := limits_open (m (multiA P.R) s.p s.c) isOpen_univ isOpen_ne fun k V K hK _ hW =>
    (boundA hA V hK fun i j l => Set.disjoint_left.2 fun x hx hy => hW i j l (Set.mk_mem_prod hx hy) rfl).sub s.hp s.hc
  obtain ⟨q', e', hq', he', h'⟩ := limits_open (m (multiP X) (s.p ∘ q) (s.c ∘ e)) (isOpen_cube X.d) (isOpen_apart X.d_pos) fun k V K hK hO hW =>
    (boundP hP V hK hO hW).sub (s.hp.comp hq) (s.hc.comp he)
  refine ⟨q ∘ q', e ∘ e', hq.comp hq', he.comp he', fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨hc, hd⟩ := hl
    set f : Fin l.length → Test := fun j => (l.get j).2
    have ht : tests l = List.ofFn f := by
      conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
      rfl
    rw [ht] at hc hd
    obtain ⟨c, h⟩ := h _ (fun j => (l.get j).1) f (fun j => hc _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)) (fun _ => Set.subset_univ _) fun i j lt p hp e =>
      Set.disjoint_left.1 (List.pairwise_ofFn.1 hd lt) hp.1 (e ▸ hp.2)
    refine ⟨c, ?_⟩
    have := h.sub hq' he'
    simp only [famA, ← corrA_ofFn] at this
    rwa [show (List.ofFn fun j => ((l.get j).1, f j)) = l from List.ofFn_get l] at this
  · set f : Fin l.length → Test := fun j => (l.get j).2
    have ht : tests l = List.ofFn f := by
      conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
      rfl
    rw [ht, sepP_ofFn] at hl
    obtain ⟨c, h⟩ := h' _ (fun j => (l.get j).1) f hl.1 hl.2.1 hl.2.2
    refine ⟨c, ?_⟩
    simp only [famP] at h
    rwa [show (List.ofFn fun j => ((l.get j).1, f j)) = l from List.ofFn_get l] at h

theorem periodicLimits {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Leaves P.R z D) {X : Auxiliary P} (hP : PeriodicEstimate X) :
    PeriodicLimits X := fun s _ => converges hA hP s

end LatticeDag.Split
