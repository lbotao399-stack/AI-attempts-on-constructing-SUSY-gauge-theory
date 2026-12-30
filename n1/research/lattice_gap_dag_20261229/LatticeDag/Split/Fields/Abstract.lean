import LatticeDag.Compact
import LatticeDag.XiSymmetry

/-!
# Limits of bounded multilinear functionals of separated tests

General mathematics, used for the words of A and for the words of P. A family `Λ i N` of functionals that are linear in each label and each test, and are
bounded on countably many boxes of supports, converges along one choice of cutoffs and periods on all these boxes.
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact

/-- Correlation functions, at period `i` and cutoff `N`, of all words. -/
abbrev Fam := ℕ → ℕ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Test) → ℂ

/-- The supports lie in the sets `K j`. -/
def InBox {k : ℕ} (K : Fin k → Set E4) (f : Fin k → Test) : Prop := ∀ j, tsupport (f j) ⊆ K j

/-- Linear in each label and in each test. -/
structure Multi (Λ : Fam) : Prop where
  addL : ∀ i N k V f (a : Fin k) x y, Λ i N k (update V a (x + y)) f = Λ i N k (update V a x) f + Λ i N k (update V a y) f
  smulL : ∀ i N k V f (a : Fin k) (c : ℂ) x, Λ i N k (update V a (c • x)) f = c * Λ i N k (update V a x) f
  addR : ∀ i N k V f (a : Fin k) x y, Λ i N k V (update f a (x + y)) = Λ i N k V (update f a x) + Λ i N k V (update f a y)
  smulR : ∀ i N k V f (a : Fin k) (c : ℂ) x, Λ i N k V (update f a (c • x)) = c * Λ i N k V (update f a x)

/-- The estimate for one box: a constant for each period, and one constant for all periods in the limit of the cutoff. -/
def Bound (Λ : Fam) {k : ℕ} (V : Fin k → Label) (K : Fin k → Set E4) : Prop :=
  ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
    (∀ f, InBox K f → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖Λ i N k V f‖ ≤ A * semi s f + η) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f, InBox K f → ‖Λ i N k V f‖ ≤ C * semi s f

theorem Multi.zeroL {Λ : Fam} (h : Multi Λ) (i N k V f) (a : Fin k) : Λ i N k (update V a 0) f = 0 := by
  have := h.smulL i N k V f a 0 0
  rwa [zero_mul, smul_zero] at this

theorem Multi.subR {Λ : Fam} (h : Multi Λ) (i N k V) (f : Fin k → Test) (a : Fin k) (t : Test) :
    Λ i N k V f - Λ i N k V (update f a t) = Λ i N k V (update f a (f a - t)) := by
  have := h.addR i N k V f a (f a - t) t
  rw [sub_add_cancel, update_eq_self] at this
  rw [this]; ring

theorem tsupport_smul_sub (c : ℂ) (f : Test) : tsupport (c • f : Test) ⊆ tsupport f := by
  refine closure_mono fun x hx h => hx ?_
  rw [SchwartzMap.smul_apply, h, smul_zero]

/-- The tests with support in `K`. -/
def within (K : Set E4) : Submodule ℂ Test where
  carrier := {f | tsupport f ⊆ K}
  zero_mem' := by
    have : tsupport ((0 : Test) : E4 → ℂ) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
    simp only [Set.mem_setOf_eq, this, Set.empty_subset]
  add_mem' {f g} hf hg := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport f).union (isClosed_tsupport g)) |>.trans (Set.union_subset hf hg)
    by_contra h
    have h1 : y ∉ tsupport f := fun h' => h (Or.inl h')
    have h2 : y ∉ tsupport g := fun h' => h (Or.inr h')
    exact hy (by rw [SchwartzMap.add_apply, image_eq_zero_of_nmem_tsupport h1, image_eq_zero_of_nmem_tsupport h2, add_zero])
  smul_mem' c f hf := by
    refine Set.Subset.trans (tsupport_smul_sub c f) hf

theorem label_dense : ∃ G : Set Label, G.Countable ∧ Submodule.span ℂ G = ⊤ := by
  classical
  have : ∀ n, ∃ G : Finset Label, Submodule.span ℂ (G : Set Label) = Label.dim n := fun n =>
    (Submodule.fg_iff_finiteDimensional _).2 (inferInstance : FiniteDimensional ℂ (Label.dim n))
  choose G hG using this
  refine ⟨⋃ n, (G n : Set Label), Set.countable_iUnion fun n => (G n).countable_toSet, ?_⟩
  rw [Submodule.span_iUnion]
  simp only [hG]
  refine eq_top_iff.2 fun V _ => ?_
  have h2 : (⨆ n, labelsUpTo n) = (⨆ n, Label.dim n).map labels.subtype := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun n => ?_
    rw [Label.dim, Submodule.map_comap_subtype]
    exact (inf_eq_right.2 (le_iSup labelsUpTo n)).symm
  have h3 : (V : Classical) ∈ (⨆ n, Label.dim n).map labels.subtype := h2 ▸ V.2
  obtain ⟨W, hW, e⟩ := h3
  rwa [← Subtype.ext e]

theorem limits {Λ : Fam} (hM : Multi Λ) {J : Type} [Countable J] (n : J → ℕ) (K : ∀ j, Fin (n j) → Set E4)
    (hK : ∀ j a, IsCompact (K j a)) (hb : ∀ j V, Bound Λ V (K j)) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ ∀ j V f, InBox (K j) f → ∃ c, IterLim (fun i N => Λ (q i) (e N) (n j) V f) c := by
  classical
  obtain ⟨G, hG, spanG⟩ := label_dense
  have hT : ∀ (j : J) (a : Fin (n j)), ∃ T ⊆ (within (K j a) : Set Test), T.Countable ∧ ∀ s : Finset (ℕ × ℕ), ∀ f ∈ (within (K j a) : Set Test),
      ∀ δ > 0, ∃ t ∈ T, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f - t) < δ := fun j a => by
    obtain ⟨ρ, hρ⟩ := (hK j a).isBounded.subset_closedBall 0
    exact separable ρ _ fun f hf => Set.Subset.trans hf hρ
  choose T hTD hTc hTd using hT
  haveI : Countable G := hG.to_subtype
  haveI : ∀ j a, Countable (T j a) := fun j a => (hTc j a).to_subtype
  let I := Σ j : J, (Fin (n j) → G) × (∀ a, T j a)
  haveI : Countable I := inferInstance
  let lab : ∀ m : I, Fin (n m.1) → Label := fun m a => (m.2.1 a : Label)
  let tst : ∀ m : I, Fin (n m.1) → Test := fun m a => (m.2.2 a : Test)
  have hin : ∀ m : I, InBox (K m.1) (tst m) := fun m a => hTD m.1 a (m.2.2 a).2
  obtain ⟨e, he, h1⟩ := diag fun N (p : ℕ × I) => Λ p.1 N _ (lab p.2) (tst p.2)
  have dens : ∀ (j : J) (s : Finset (ℕ × ℕ)) (a : Fin (n j)), ∀ f ∈ within (K j a), ∀ δ > 0, ∃ t ∈ T j a,
      s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f - t) < δ := fun j s a f hf δ hδ => hTd j a s f hf δ hδ
  have c1 : ∀ j V, ∀ᶠ i in atTop, ∀ f, InBox (K j) f → ∃ l, Tendsto (fun N => Λ i (e N) (n j) V f) atTop (𝓝 l) := by
    intro j
    refine multi_ind _ G spanG ?_ ?_ ?_ ?_
    · intro V hV
      obtain ⟨A, s, hA, h⟩ := hb j V
      filter_upwards [h] with i hi
      obtain ⟨-, C, hC, hi⟩ := hi
      refine extend _ (fun a => within (K j a)) (T j) (fun a => hTD j a) (dens j s) (fun N => Λ i (e N) (n j) V) C
        (Eventually.of_forall fun N f _ a t _ => hM.subR _ _ _ _ _ _ _) (he.tendsto_atTop.eventually hi) fun f hf => ?_
      refine h1 (i, ⟨j, fun a => ⟨V a, hV a⟩, fun a => ⟨f a, hf a⟩⟩) ⟨C * semi s f, hi.mono fun N hN => hN f fun a => hTD j a (hf a)⟩
    · intro V a
      refine Eventually.of_forall fun i f _ => ⟨0, ?_⟩
      simp only [hM.zeroL]; exact tendsto_const_nhds
    · intro V a x y hx hy
      filter_upwards [hx, hy] with i hx hy f hf
      obtain ⟨l, hl⟩ := hx f hf
      obtain ⟨l', hl'⟩ := hy f hf
      exact ⟨l + l', by simpa only [hM.addL] using hl.add hl'⟩
    · intro V a c x hx
      filter_upwards [hx] with i hx f hf
      obtain ⟨l, hl⟩ := hx f hf
      exact ⟨c * l, by simpa only [hM.smulL] using hl.const_mul c⟩
  let L : ℕ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Test) → ℂ := fun i k V f => limUnder atTop fun N => Λ i (e N) k V f
  have c2 : ∀ j V, ∀ᶠ i in atTop, ∀ f, InBox (K j) f → Tendsto (fun N => Λ i (e N) (n j) V f) atTop (𝓝 (L i _ V f)) := fun j V =>
    (c1 j V).mono fun i hi f hf => tendsto_nhds_limUnder (hi f hf)
  have bd : ∀ j V, ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ i in atTop, ∀ f, InBox (K j) f → ‖L i _ V f‖ ≤ A * semi s f := fun j V => by
    obtain ⟨A, s, hA, h⟩ := hb j V
    refine ⟨A, s, ?_⟩
    filter_upwards [h, c2 j V] with i hi hl f hf
    exact le_of_forall_pos_le_add fun η hη => le_of_tendsto (hl f hf).norm (he.tendsto_atTop.eventually (hi.1 f hf η hη))
  obtain ⟨q, hq, h2⟩ := diag fun i (m : I) => L i _ (lab m) (tst m)
  have c3 : ∀ j V f, InBox (K j) f → ∃ c, Tendsto (fun i => L (q i) (n j) V f) atTop (𝓝 c) := by
    intro j
    refine multi_ind _ G spanG ?_ ?_ ?_ ?_
    · intro V hV
      obtain ⟨A, s, h⟩ := bd j V
      refine extend _ (fun a => within (K j a)) (T j) (fun a => hTD j a) (dens j s) (fun i => L (q i) (n j) V) A
        ?_ (hq.tendsto_atTop.eventually h) fun f hf => ?_
      · filter_upwards [hq.tendsto_atTop.eventually (c2 j V)] with i hi f hf a t ht
        have up : ∀ x ∈ within (K j a), InBox (K j) (update f a x) := fun x hx b => by
          by_cases e : b = a
          · subst e; simpa using hx
          · rw [update_of_ne e]; exact hf b
        refine tendsto_nhds_unique ((hi f hf).sub (hi _ (up t ht))) ?_
        simp only [hM.subR]
        exact hi _ (up _ (sub_mem (hf a) ht))
      · refine h2 ⟨j, fun a => ⟨V a, hV a⟩, fun a => ⟨f a, hf a⟩⟩ ⟨A * semi s f, h.mono fun i hi => hi f fun a => hTD j a (hf a)⟩
    · intro V a f _
      refine ⟨0, tendsto_const_nhds.congr fun i => ?_⟩
      simp only [L, hM.zeroL]
      exact (Tendsto.limUnder_eq (f := (atTop : Filter ℕ)) (g := fun _ => (0 : ℂ)) tendsto_const_nhds).symm
    · intro V a x y hx hy f hf
      obtain ⟨l, hl⟩ := hx f hf
      obtain ⟨l', hl'⟩ := hy f hf
      refine ⟨l + l', (hl.add hl').congr' ?_⟩
      filter_upwards [hq.tendsto_atTop.eventually (c2 j (update V a x)), hq.tendsto_atTop.eventually (c2 j (update V a y))] with i a1 a2
      refine Tendsto.limUnder_eq (f := atTop) (g := fun N => Λ (q i) (e N) _ (update V a (x + y)) f) ?_ |>.symm
      simpa only [hM.addL] using (a1 f hf).add (a2 f hf)
    · intro V a c x hx f hf
      obtain ⟨l, hl⟩ := hx f hf
      refine ⟨c * l, (hl.const_mul c).congr' ?_⟩
      filter_upwards [hq.tendsto_atTop.eventually (c2 j (update V a x))] with i a1
      refine Tendsto.limUnder_eq (f := atTop) (g := fun N => Λ (q i) (e N) _ (update V a (c • x)) f) ?_ |>.symm
      simpa only [hM.smulL] using (a1 f hf).const_mul c
  refine ⟨q, e, hq, he, fun j V f hf => ?_⟩
  obtain ⟨c, hc⟩ := c3 j V f hf
  exact ⟨c, fun i => L (q i) _ V f, (hq.tendsto_atTop.eventually (c2 j V)).mono fun i hi => hi f hf, hc⟩

/-! ## Countably many boxes contain all separated supports -/

/-- Finite unions of balls from a countable list. -/
def blob (s : Finset (ℕ × ℕ)) : Set E4 :=
  ⋃ p ∈ s, Metric.closedBall (TopologicalSpace.denseSeq E4 p.1) (1 / ((p.2 : ℝ) + 1))

theorem blob_compact (s : Finset (ℕ × ℕ)) : IsCompact (blob s) := s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem exists_blob {A U : Set E4} (hA : IsCompact A) (hU : IsOpen U) (h : A ⊆ U) : ∃ s, A ⊆ interior (blob s) ∧ blob s ⊆ U := by
  classical
  have : ∀ x ∈ A, ∃ p : ℕ × ℕ, x ∈ Metric.ball (TopologicalSpace.denseSeq E4 p.1) (1 / ((p.2 : ℝ) + 1)) ∧
      Metric.closedBall (TopologicalSpace.denseSeq E4 p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U := fun x hx => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x (h hx)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < r / 2 by positivity)
    have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E4).exists_dist_lt x hp
    refine ⟨(n, m), hn, fun y hy => hb ?_⟩
    have := dist_triangle y (TopologicalSpace.denseSeq E4 n) x
    rw [dist_comm (TopologicalSpace.denseSeq E4 n) x] at this
    have hy' := Metric.mem_closedBall.1 hy
    exact Metric.mem_ball.2 (by simp only at hy'; linarith)
  choose! p hp hq using this
  obtain ⟨t, ht, hc⟩ := hA.elim_nhds_subcover (fun x => Metric.ball (TopologicalSpace.denseSeq E4 (p x).1) (1 / (((p x).2 : ℝ) + 1)))
    fun x hx => Metric.isOpen_ball.mem_nhds (hp x hx)
  refine ⟨t.image p, hc.trans (interior_maximal (fun x hx => ?_) (isOpen_biUnion fun _ _ => Metric.isOpen_ball)), Set.iUnion₂_subset fun r hr => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨p y, Finset.mem_image_of_mem p hy, Metric.ball_subset_closedBall hxy⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
    exact hq y (ht y hy)

/-- Compact sets in `O` whose pairs lie in the open set `W` have such neighbourhoods from the countable list. -/
theorem exists_boxes {k : ℕ} {A : Fin k → Set E4} (hA : ∀ j, IsCompact (A j)) {O : Set E4} (hO : IsOpen O) (hAO : ∀ j, A j ⊆ O)
    {W : Set (E4 × E4)} (hW : IsOpen W) (h : ∀ i j, i < j → A i ×ˢ A j ⊆ W) :
    ∃ s : Fin k → Finset (ℕ × ℕ), (∀ j, A j ⊆ interior (blob (s j))) ∧ (∀ j, blob (s j) ⊆ O) ∧ ∀ i j, i < j → blob (s i) ×ˢ blob (s j) ⊆ W := by
  classical
  have : ∀ i j, ∃ u v : Set E4, IsOpen u ∧ IsOpen v ∧ A i ⊆ u ∧ A j ⊆ v ∧ (i < j → u ×ˢ v ⊆ W) := fun i j => by
    by_cases l : i < j
    · obtain ⟨u, v, hu, hv, a, b, c⟩ := generalized_tube_lemma (hA i) (hA j) hW (h i j l)
      exact ⟨u, v, hu, hv, a, b, fun _ => c⟩
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.subset_univ _, Set.subset_univ _, fun h => (l h).elim⟩
  choose u v hu hv au av huv using this
  choose s h1 h2 using fun j => exists_blob (hA j) (U := O ∩ ((⋂ i, u j i) ∩ ⋂ i, v i j))
    (hO.inter ((isOpen_iInter_of_finite fun i => hu j i).inter (isOpen_iInter_of_finite fun i => hv i j)))
    (Set.subset_inter (hAO j) (Set.subset_inter (Set.subset_iInter fun i => au j i) (Set.subset_iInter fun i => av i j)))
  refine ⟨s, h1, fun j => (h2 j).trans Set.inter_subset_left, fun i j l => (Set.prod_mono ?_ ?_).trans (huv i j l)⟩
  · exact fun x hx => Set.mem_iInter.1 (h2 i hx).2.1 j
  · exact fun x hx => Set.mem_iInter.1 (h2 j hx).2.2 i

/-- **All words of a class converge along one choice.** `O` and `W` are open: `W` says which pairs of points are separated. -/
theorem limits_open {Λ : Fam} (hM : Multi Λ) {O : Set E4} (hO : IsOpen O) {W : Set (E4 × E4)} (hW : IsOpen W)
    (hb : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) →
      (∀ i j, i < j → K i ×ˢ K j ⊆ W) → Bound Λ V K) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), (∀ j, HasCompactSupport (f j)) →
      (∀ j, tsupport (f j) ⊆ O) → (∀ i j, i < j → tsupport (f i) ×ˢ tsupport (f j) ⊆ W) →
        ∃ c, IterLim (fun i N => Λ (q i) (e N) k V f) c := by
  let J := {p : Σ k, Fin k → Finset (ℕ × ℕ) // (∀ j, blob (p.2 j) ⊆ O) ∧ ∀ i j, i < j → blob (p.2 i) ×ˢ blob (p.2 j) ⊆ W}
  haveI : Countable J := inferInstance
  obtain ⟨q, e, hq, he, h⟩ := limits hM (J := J) (fun p => p.1.1) (fun p j => blob (p.1.2 j)) (fun _ _ => blob_compact _)
    fun p V => hb _ V _ (fun _ => blob_compact _) p.2.1 p.2.2
  refine ⟨q, e, hq, he, fun k V f hf hO' hW' => ?_⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_boxes (fun j => (hf j).isCompact) hO hO' hW hW'
  exact h ⟨⟨k, s⟩, h2, h3⟩ V f fun j => (h1 j).trans interior_subset

end LatticeDag.Split
