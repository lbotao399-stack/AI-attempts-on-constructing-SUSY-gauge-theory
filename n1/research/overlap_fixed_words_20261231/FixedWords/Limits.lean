import FixedWords.Windows

/-! Two different orders suffice for the diagonal extraction in LatticeDag.Split.Fields.Abstract, lines 81–167 and 217–230. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi

theorem window_limits {Λ : Fam} (hM : Multi Λ) {J : Type} [Countable J] (n : J → ℕ) (K : ∀ j, Fin (n j) → Set E4)
    (hK : ∀ j a, IsCompact (K j a)) (hb : ∀ j V, Windows Λ V (K j)) :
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
      obtain ⟨-, C, t, hC, hi⟩ := hi
      refine extend _ (fun a => within (K j a)) (T j) (fun a => hTD j a) (dens j t) (fun N => Λ i (e N) (n j) V) C
        (Eventually.of_forall fun N f _ a t _ => hM.subR _ _ _ _ _ _ _) (he.tendsto_atTop.eventually hi) fun f hf => ?_
      refine h1 (i, ⟨j, fun a => ⟨V a, hV a⟩, fun a => ⟨f a, hf a⟩⟩) ⟨C * semi t f, hi.mono fun N hN => hN f fun a => hTD j a (hf a)⟩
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

/-- **All words of a class converge along one choice.** `O` and `W` are open: `W` says which pairs of points are separated. -/
theorem window_limits_open {Λ : Fam} (hM : Multi Λ) {O : Set E4} (hO : IsOpen O) {W : Set (E4 × E4)} (hW : IsOpen W)
    (hb : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) →
      (∀ i j, i < j → K i ×ˢ K j ⊆ W) → Windows Λ V K) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), (∀ j, HasCompactSupport (f j)) →
      (∀ j, tsupport (f j) ⊆ O) → (∀ i j, i < j → tsupport (f i) ×ˢ tsupport (f j) ⊆ W) →
        ∃ c, IterLim (fun i N => Λ (q i) (e N) k V f) c := by
  let J := {p : Σ k, Fin k → Finset (ℕ × ℕ) // (∀ j, blob (p.2 j) ⊆ O) ∧ ∀ i j, i < j → blob (p.2 i) ×ˢ blob (p.2 j) ⊆ W}
  haveI : Countable J := inferInstance
  obtain ⟨q, e, hq, he, h⟩ := window_limits hM (J := J) (fun p => p.1.1) (fun p j => blob (p.1.2 j)) (fun _ _ => blob_compact _)
    fun p V => hb _ V _ (fun _ => blob_compact _) p.2.1 p.2.2
  refine ⟨q, e, hq, he, fun k V f hf hO' hW' => ?_⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_boxes (fun j => (hf j).isCompact) hO hO' hW hW'
  exact h ⟨⟨k, s⟩, h2, h3⟩ V f fun j => (h1 j).trans interior_subset

end FixedWords

#print axioms FixedWords.window_limits
#print axioms FixedWords.window_limits_open
