import TorusSum.Flux

/-! # The leaf `TorusSum`

For fields with small supports the variation of each field is the flux through a patch around it (`ward_at`), and the patches add up to a function that is one
on all fields (`flux_exists`). The variation is linear in each test function, so a partition of unity gives the general case. -/

noncomputable section

open scoped SchwartzMap Topology ContDiff
open Filter SchwartzKernel Metric
open GoT (Test Theory)
open LatticeGap.Xi (Word tests partialT SepP Rules Periodic varied)
open LatticeDag.Xi (WardP)

namespace TorusSum

variable {T : Theory} {d : ℝ} {ν : Word T.L → ℂ} {J : Fin 4 → T.L} {δ : Module.End ℂ T.L}

/-- `F` is one near `g` and zero near all translates of `g` and near the tests of `l`. -/
structure Patch (d : ℝ) (F g : Test) (l : List Test) : Prop where
  compact : HasCompactSupport F
  cube : tsupport F ⊆ cube d
  one : ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1
  self : ∀ x ∈ tsupport F, ∀ y ∈ tsupport g, ∀ k, x = y + per d k → k = 0
  off : ∀ f ∈ l, Away d (tsupport F) (tsupport f)

theorem exists_patch' (hd : 0 < d) {g : Test} {l : List Test} (h : SepP d (g :: l)) {p : E} (small : tsupport g ⊆ closedBall p (d / 4)) :
    ∃ F, Patch d F g l := by
  obtain ⟨⟨cg, sg, ag⟩, hl⟩ := sep_cons.1 h
  obtain ⟨F, a, b, c, e, f⟩ := exists_patch hd cg.isCompact sg small (B := ⋃ f ∈ {f | f ∈ l}, tsupport (f : E → ℂ))
    (l.finite_toSet.isClosed_biUnion fun f _ => isClosed_tsupport _) (Set.iUnion₂_subset fun f hf => (hl.1 f hf).2)
    fun x hx y hy => by obtain ⟨f, hf, q⟩ := Set.mem_iUnion₂.1 hy; exact ag f hf x hx y q
  exact ⟨F, a, b, c, f, fun f hf => e.mono subset_rfl (Set.subset_biUnion_of_mem (u := fun f : Test => tsupport (f : E → ℂ)) hf)⟩

theorem Patch.deriv {F g : Test} {l : List Test} (h : Patch d F g l) (μ : Fin 4) : Away d (tsupport (partialT μ F)) (tsupport g) := by
  intro x hx y hy k e
  have k0 := h.self x (partial_sub μ F hx) y hy k e
  subst k0
  rw [per_zero, add_zero] at e
  subst e
  obtain ⟨O, hO, gO, F1⟩ := h.one
  refine not_mem_tsupport_iff_eventuallyEq.2 ?_ hx
  filter_upwards [hO.mem_nhds (gO hy)] with z hz
  have : (F : E → ℂ) =ᶠ[𝓝 z] fun _ => 1 := by filter_upwards [hO.mem_nhds hz] with w hw using F1 w hw
  change fderiv ℝ F z _ = 0
  rw [this.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]

theorem Patch.wrap {F g : Test} {l : List Test} (h : Patch d F g l) {y : E} (hy : y ∈ tsupport g) : ∀ᶠ z in 𝓝 y, wrap d F z = 1 := by
  obtain ⟨O, hO, gO, F1⟩ := h.one
  exact wrap_near_one (by filter_upwards [hO.mem_nhds (gO hy)] with z hz using F1 z hz) fun k k0 q => k0 (h.self _ q y hy k rfl)

theorem away_wrap {F g : Test} (h : Away d (tsupport F) (tsupport g)) {y : E} (hy : y ∈ tsupport g) : ∀ᶠ z in 𝓝 y, TorusSum.wrap d F z = 0 :=
  wrap_near_zero fun k q => h _ q y hy k rfl

/-- The Ward identity for a field at any place of the word. -/
theorem ward_at (R : Rules T (SepP d) ν) (oδ : ∀ V, T.par (δ V) = -δ (T.par V)) (W : WardP T d ν J δ)
    {V : T.L} {g F : Test} {a b : Word T.L} (s : SepP d (tests (a ++ (V, g) :: b))) (h : Patch d F g (tests (a ++ b))) :
    ν (flip a ++ (δ V, g) :: b) = ∑ μ, ν ((J μ, partialT μ F) :: (a ++ (V, g) :: b)) := by
  have pm (a' : Word T.L) (ha : tests a' = tests a) (U : T.L) : (tests (a ++ (V, g) :: b)).Perm (tests ((U, g) :: (a' ++ b))) := by
    simp only [tests, List.map_append, List.map_cons] at ha ⊢
    rw [ha]; exact List.perm_middle
  have front (a' : Word T.L) (ha : tests a' = tests a) (U : T.L) : ν ((δ U, g) :: (a' ++ b)) = ∑ μ, ν ((J μ, partialT μ F) :: (U, g) :: (a' ++ b)) := by
    refine (W U g F (a' ++ b) (sep_perm (pm a' ha U) s) h.compact h.cube h.one (fun x hx y hy k e => h.self x hx y hy k (PiLp.ext e))
      fun f hf x hx y hy => apart_iff.2 (h.off f ?_ x hx y hy)).symm
    simp only [tests, List.map_append] at ha hf ⊢
    rwa [ha] at hf
  have dF (μ : Fin 4) (a' : Word T.L) (ha : tests a' = tests a) (U : T.L) : SepP d (tests ([(J μ, partialT μ F)] ++ (U, g) :: (a' ++ b))) := by
    refine sep_cons.2 ⟨⟨h.compact.of_isClosed_subset (isClosed_tsupport _) (partial_sub μ F), (partial_sub μ F).trans h.cube, fun f hf => ?_⟩,
      sep_perm (pm a' ha U) s⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.deriv μ
    · refine (h.off f ?_).mono (partial_sub μ F) subset_rfl
      simp only [tests, List.map_append] at ha hf ⊢
      rwa [ha] at hf
  have ev {A : T.L} (hA : T.par A = A) : ν (flip a ++ (δ A, g) :: b) = ∑ μ, ν ((J μ, partialT μ F) :: (a ++ (A, g) :: b)) := by
    have o : T.par (δ A) = -δ A := by rw [oδ, hA]
    have m : ν (flip a ++ (δ A, g) :: b) = ν ((δ A, g) :: (a ++ b)) := (move_odd R o g a [] b (sep_perm (pm a rfl _) s)).symm
    rw [m, front a rfl]
    exact Finset.sum_congr rfl fun μ _ => move_even R hA g a [(J μ, partialT μ F)] b (dF μ a rfl A)
  have od {B : T.L} (hB : T.par B = -B) : ν (flip a ++ (δ B, g) :: b) = ∑ μ, ν ((J μ, partialT μ F) :: (a ++ (B, g) :: b)) := by
    have e : T.par (δ B) = δ B := by rw [oδ, hB, map_neg, neg_neg]
    have m : ν (flip a ++ (δ B, g) :: b) = ν ((δ B, g) :: (flip a ++ b)) :=
      (move_even R e g (flip a) [] b (sep_perm (pm _ (tests_flip a) _) s)).symm
    rw [m, front _ (tests_flip a)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have := move_odd R hB g (flip a) [(J μ, partialT μ F)] b (dF μ _ (tests_flip a) B)
    rwa [flip_flip] at this
  obtain ⟨A, B, hA, hB, rfl, -⟩ := split_parity V
  have s1 : SepP d (tests (flip a ++ (δ A, g) :: b)) := by simpa [tests, flip, Function.comp_def] using s
  rw [map_add, label_add R s1, ev hA, od hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have s2 : SepP d (tests (((J μ, partialT μ F) :: a) ++ (A, g) :: b)) :=
    sep_congr (dF μ a rfl A) (by simp only [tests, List.map_append, List.map_cons, List.cons_append, List.map_nil, List.nil_append]; exact (List.perm_middle.symm).cons _)
  exact (label_add R s2).symm

/-- The variation of a word with small supports is the flux of one function. -/
theorem flux_exists (hd : 0 < d) (R : Rules T (SepP d) ν) (oδ : ∀ V, T.par (δ V) = -δ (T.par V))
    (W : WardP T d ν J δ) : ∀ (b a : Word T.L), SepP d (tests (a ++ b)) → (∀ g ∈ tests b, ∃ p, tsupport g ⊆ closedBall p (d / 4)) →
    ∃ F : Test, HasCompactSupport F ∧ tsupport F ⊆ cube d ∧ (∀ g ∈ tests a, Away d (tsupport F) (tsupport g)) ∧
      (∀ g ∈ tests b, ∀ y ∈ tsupport g, ∀ᶠ z in 𝓝 y, wrap d F z = 1) ∧
      (∀ μ, ∀ g ∈ tests b, Away d (tsupport (partialT μ F)) (tsupport g)) ∧
      varied δ ν (flip a) b = ∑ μ, ν ((J μ, partialT μ F) :: (a ++ b))
  | [], a, s, _ => by
    refine ⟨0, (sep_cons.1 (sep_zero s)).1.1, tsupport_zero_sub _, fun g _ x hx => (tsupport_zero_sub ∅ hx).elim, by simp [tests],
      by simp [tests], ?_⟩
    have z (μ : Fin 4) : ν ((J μ, partialT μ 0) :: (a ++ [])) = 0 := by
      rw [show partialT μ 0 = 0 from map_zero _]; exact test_zero R s
    rw [Finset.sum_congr rfl fun μ _ => z μ, Finset.sum_const_zero]; rfl
  | (V, g) :: b, a, s, small => by
    obtain ⟨p, hp⟩ := small g (by simp [tests])
    have s0 : SepP d (g :: tests (a ++ b)) := sep_perm (by simp only [tests, List.map_append, List.map_cons]; exact List.perm_middle) s
    obtain ⟨F₀, h₀⟩ := exists_patch' hd s0 hp
    obtain ⟨F₁, c₁, q₁, a₁, w₁, e₁, v₁⟩ := flux_exists hd R oδ W b (a ++ [(V, g)]) (by simpa using s)
      fun f hf => small f (List.mem_cons_of_mem _ hf)
    have ma {f} (hf : f ∈ tests a) : f ∈ tests (a ++ b) := by simp only [tests, List.map_append, List.mem_append]; exact Or.inl hf
    have mb {f} (hf : f ∈ tests b) : f ∈ tests (a ++ b) := by simp only [tests, List.map_append, List.mem_append]; exact Or.inr hf
    have ma' {f} (hf : f ∈ tests a) : f ∈ tests (a ++ [(V, g)]) := by simp only [tests, List.map_append, List.mem_append]; exact Or.inl hf
    have mg : g ∈ tests (a ++ [(V, g)]) := by simp [tests]
    have cl : IsClosed (tsupport F₀ ∪ tsupport F₁) := (isClosed_tsupport _).union (isClosed_tsupport _)
    have sub : tsupport (F₀ + F₁) ⊆ tsupport F₀ ∪ tsupport F₁ :=
      (suppIn _ cl).add_mem (x := F₀) (y := F₁) Set.subset_union_left Set.subset_union_right
    have pa (μ : Fin 4) : partialT μ (F₀ + F₁) = partialT μ F₀ + partialT μ F₁ := map_add _ F₀ F₁
    have dsub (μ : Fin 4) : tsupport (partialT μ (F₀ + F₁)) ⊆ tsupport (partialT μ F₀) ∪ tsupport (partialT μ F₁) := by
      rw [pa]
      exact (suppIn _ ((isClosed_tsupport _).union (isClosed_tsupport _))).add_mem (x := partialT μ F₀) (y := partialT μ F₁)
        Set.subset_union_left Set.subset_union_right
    have un {A B C D : Set E} (h : A ⊆ B ∪ C) (hB : Away d B D) (hC : Away d C D) : Away d A D :=
      fun x hx => (h hx).elim (hB x) (hC x)
    have sep₀ (μ : Fin 4) : SepP d (partialT μ F₀ :: tests (a ++ (V, g) :: b)) := by
      refine sep_cons.2 ⟨⟨h₀.compact.of_isClosed_subset (isClosed_tsupport _) (partial_sub μ F₀), (partial_sub μ F₀).trans h₀.cube, fun f hf => ?_⟩, s⟩
      simp only [tests, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | hf
      · exact (h₀.off f (ma hf)).mono (partial_sub μ F₀) subset_rfl
      · exact h₀.deriv μ
      · exact (h₀.off f (mb hf)).mono (partial_sub μ F₀) subset_rfl
    have sep₁ (μ : Fin 4) : SepP d (partialT μ F₁ :: tests (a ++ (V, g) :: b)) := by
      refine sep_cons.2 ⟨⟨c₁.of_isClosed_subset (isClosed_tsupport _) (partial_sub μ F₁), (partial_sub μ F₁).trans q₁, fun f hf => ?_⟩, s⟩
      simp only [tests, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | hf
      · exact (a₁ f (ma' hf)).mono (partial_sub μ F₁) subset_rfl
      · exact (a₁ _ mg).mono (partial_sub μ F₁) subset_rfl
      · exact e₁ μ f hf
    refine ⟨F₀ + F₁, (h₀.compact.isCompact.union c₁.isCompact).of_isClosed_subset (isClosed_tsupport _) sub, sub.trans (Set.union_subset h₀.cube q₁),
      fun f hf => un sub (h₀.off f (ma hf)) (a₁ f (ma' hf)), fun f hf y hy => ?_, fun μ f hf => ?_, ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · filter_upwards [h₀.wrap hy, away_wrap (a₁ _ mg) hy] with z z0 z1
        rw [wrap_add, z0, z1, add_zero]
      · filter_upwards [away_wrap (h₀.off f (mb hf)) hy, w₁ f hf y hy] with z z0 z1
        rw [wrap_add, z0, z1, zero_add]
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact un (dsub μ) (h₀.deriv μ) ((a₁ _ mg).mono (partial_sub μ F₁) subset_rfl)
      · exact un (dsub μ) ((h₀.off f (mb hf)).mono (partial_sub μ F₀) subset_rfl) (e₁ μ f hf)
    · have f1 : flip (a ++ [(V, g)]) = flip a ++ [(T.par V, g)] := by simp [flip]
      rw [f1] at v₁
      rw [show varied δ ν (flip a) ((V, g) :: b) = ν (flip a ++ (δ V, g) :: b) + varied δ ν (flip a ++ [(T.par V, g)]) b from rfl, v₁,
        ward_at R oδ W s h₀, List.append_assoc, List.singleton_append, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have := R.test [] (a ++ (V, g) :: b) (J μ) 1 (partialT μ F₀) (partialT μ F₁) (sep₀ μ) (sep₁ μ)
      rw [one_smul, one_mul] at this
      rw [pa]; exact this.symm

theorem varied_small (hd : 0 < d) (R : Rules T (SepP d) ν) (P : Periodic T d ν)
    (oδ : ∀ V, T.par (δ V) = -δ (T.par V)) (cJ : ∑ μ, T.der μ (J μ) = 0) (W : WardP T d ν J δ) (l : Word T.L) (s : SepP d (tests l))
    (small : ∀ g ∈ tests l, ∃ p, tsupport g ⊆ closedBall p (d / 4)) : varied δ ν [] l = 0 := by
  obtain ⟨F, c, q, -, w, e, v⟩ := flux_exists hd R oδ W l [] s small
  refine v.trans (flux_total hd R P cJ s q (fun μ => sep_cons.2 ⟨⟨?_, (partial_sub μ F).trans q, e μ⟩, s⟩) w)
  exact c.of_isClosed_subset (isClosed_tsupport _) (partial_sub μ F)

/-! ## The variation is linear in each test function -/

section
variable (R : Rules T (SepP d) ν)
include R

theorem varied_pre (U : T.L) (c : ℂ) (f f' : Test) (p : Word T.L) : ∀ (b q : Word T.L), SepP d (tests (p ++ (U, f) :: (q ++ b))) →
    SepP d (tests (p ++ (U, f') :: (q ++ b))) → varied δ ν (p ++ (U, c • f + f') :: q) b =
      c * varied δ ν (p ++ (U, f) :: q) b + varied δ ν (p ++ (U, f') :: q) b
  | [], _, _, _ => by simp [varied]
  | (V, g) :: b, q, h, h' => by
    have t := R.test p (q ++ (δ V, g) :: b) U c f f' (by simpa [tests] using h) (by simpa [tests] using h')
    have i := varied_pre U c f f' p b (q ++ [(T.par V, g)]) (by simpa [tests] using h) (by simpa [tests] using h')
    simp only [varied, List.append_assoc, List.cons_append] at t i ⊢
    rw [t, i]; ring

theorem varied_mid (U : T.L) (c : ℂ) (f f' : Test) (b : Word T.L) : ∀ (a p : Word T.L), SepP d (tests (p ++ (a ++ (U, f) :: b))) →
    SepP d (tests (p ++ (a ++ (U, f') :: b))) → varied δ ν p (a ++ (U, c • f + f') :: b) =
      c * varied δ ν p (a ++ (U, f) :: b) + varied δ ν p (a ++ (U, f') :: b)
  | [], p, h, h' => by
    have t := R.test p b (δ U) c f f' (by simpa [tests] using h) (by simpa [tests] using h')
    have i := varied_pre (δ := δ) R (T.par U) c f f' p b [] (by simpa [tests] using h) (by simpa [tests] using h')
    simp only [varied, List.nil_append] at t i ⊢
    rw [t, i]; ring
  | (V, g) :: a, p, h, h' => by
    have t := R.test (p ++ (δ V, g) :: a) b U c f f' (by simpa [tests] using h) (by simpa [tests] using h')
    have i := varied_mid U c f f' b a (p ++ [(T.par V, g)]) (by simpa [tests] using h) (by simpa [tests] using h')
    simp only [varied, List.append_assoc, List.cons_append] at t i ⊢
    rw [t, i]; ring

end

theorem varied_zero (hd : 0 < d) (R : Rules T (SepP d) ν) (P : Periodic T d ν)
    (oδ : ∀ V, T.par (δ V) = -δ (T.par V)) (cJ : ∑ μ, T.der μ (J μ) = 0) (W : WardP T d ν J δ) : ∀ (b a : Word T.L),
    SepP d (tests (a ++ b)) → (∀ g ∈ tests a, ∃ p, tsupport g ⊆ closedBall p (d / 4)) → varied δ ν [] (a ++ b) = 0
  | [], a, s, small => varied_small hd R P oδ cJ W _ s (by simpa using small)
  | (V, g) :: b, a, s, small => by
    have mid (f : Test) : (tests (a ++ (V, f) :: b)).Perm (f :: tests (a ++ b)) := by
      simp only [tests, List.map_append, List.map_cons]; exact List.perm_middle
    have s' {f : Test} (hf : tsupport f ⊆ tsupport g) : SepP d (tests (a ++ (V, f) :: b)) :=
      sep_perm (mid f).symm (sep_sub (sep_perm (mid g) s) hf)
    have cg : HasCompactSupport g := (s.1 g (by simp [tests])).1
    refine zero_of_small cg.isCompact (by linarith : 0 < d / 4) (ℓ := fun f => varied δ ν [] (a ++ (V, f) :: b))
      (fun c f f' hf hf' => varied_mid R V c f f' b a [] (s' hf) (s' hf')) (fun x _ f hf small' => ?_) g subset_rfl
    have := varied_zero hd R P oδ cJ W b (a ++ [(V, f)]) (by simpa [tests] using s' hf) fun u hu => by
      simp only [tests, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact small u hu
      · exact ⟨x, small'⟩
    simpa using this

/-- **The leaf.** The parity of the current is not used: the current stays in front of the word. -/
theorem torusSum : LatticeDag.Xi.TorusSum := fun _ _ _ _ _ hd R P _ oδ cJ W l s =>
  varied_zero hd R P oδ cJ W l [] s (by simp [tests])

end TorusSum
