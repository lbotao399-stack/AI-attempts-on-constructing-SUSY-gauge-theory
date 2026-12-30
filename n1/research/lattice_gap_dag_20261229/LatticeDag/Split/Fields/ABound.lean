import LatticeDag.Split.Fields.Abstract
import LatticeDag.Bounds

/-!
# The estimate for all separated words of A

`BoundsSplit.word_bounds` (chessboard) holds for all words with supports at a positive distance, also at equal times. So its premises, which are leaves of
`Bounds.lean`, bound all separated words of A, uniformly in the tests. `Bounds.lean` uses this only for words ordered in time.
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit

variable {tr : Trajectory}

/-- The words of A. -/
def famA (R : Renormalization tr) : Fam := fun i N _ V f => R.corr i N V f

theorem corr_add_right (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (x y : Test) :
    R.corr i N V (update f a (x + y)) = R.corr i N V (update f a x) + R.corr i N V (update f a y) := by
  have up : ∀ x, (fun j => R.field i N (V j) (update f a x j)) = update (fun j => R.field i N (V j) (f j)) a (R.field i N (V a) x) := fun x => by
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [update_of_ne e]
  have h : R.field i N (V a) (x + y) = R.field i N (V a) x + R.field i N (V a) y := by
    simp only [field_eq, smear_add_right, expect_add _ _ (good_smear R i N (V a) x) (good_smear R i N (V a) y), map_add]
    funext U; simp only [Pi.add_apply, Pi.sub_apply]; abel
  simp only [corr_eq, up, h]
  exact ev_add i N _ (fun j => good_field R i N _ _) a (good_field R i N _ _) (good_field R i N _ _)

theorem corr_smul_right (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (c : ℂ) (x : Test) :
    R.corr i N V (update f a (c • x)) = c * R.corr i N V (update f a x) := by
  have up : ∀ x, (fun j => R.field i N (V j) (update f a x j)) = update (fun j => R.field i N (V j) (f j)) a (R.field i N (V a) x) := fun x => by
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [update_of_ne e]
  simp only [corr_eq, up, field_smul_right, ev_smul]

theorem multiA (R : Renormalization tr) : Multi (famA R) where
  addL i N _ V f a x y := corr_add_left R i N V f a x y
  smulL i N _ V f a c x := corr_smul_left R i N V f a c x
  addR i N _ V f a x y := corr_add_right R i N V f a x y
  smulR i N _ V f a c x := corr_smul_right R i N V f a c x

/-- `Bound` at sub-sequences. -/
theorem Bound.sub {Λ : Fam} {k : ℕ} {V : Fin k → Label} {K : Fin k → Set E4} (h : Bound Λ V K) {q e : ℕ → ℕ} (hq : StrictMono q)
    (he : StrictMono e) : Bound (fun i N => Λ (q i) (e N)) V K := by
  obtain ⟨A, s, hA, h⟩ := h
  refine ⟨A, s, hA, (hq.tendsto_atTop.eventually h).mono fun i ⟨h1, C, hC, h2⟩ => ⟨fun f hf η hη => he.tendsto_atTop.eventually (h1 f hf η hη),
    C, hC, he.tendsto_atTop.eventually h2⟩⟩

theorem Bound.zero {Λ : Fam} {k : ℕ} {V : Fin k → Label} {K : Fin k → Set E4} (h : ∀ i N f, Λ i N k V f = 0) : Bound Λ V K :=
  ⟨0, ∅, le_rfl, Eventually.of_forall fun i => ⟨fun f _ η hη => Eventually.of_forall fun N => by rw [h, norm_zero]; linarith,
    0, le_rfl, Eventually.of_forall fun N f _ => by rw [h, norm_zero, zero_mul]⟩⟩

theorem Bound.add {Λ : Fam} {k : ℕ} {V V' W : Fin k → Label} {K : Fin k → Set E4} (hx : Bound Λ V K) (hy : Bound Λ V' K)
    (e : ∀ i N f, Λ i N k W f = Λ i N k V f + Λ i N k V' f) : Bound Λ W K := by
  classical
  obtain ⟨A, s, hA, hx⟩ := hx
  obtain ⟨A', s', hA', hy⟩ := hy
  refine ⟨A + A', s ∪ s', add_nonneg hA hA', ?_⟩
  filter_upwards [hx, hy] with i hx hy
  obtain ⟨hx, C, hC, hx'⟩ := hx
  obtain ⟨hy, C', hC', hy'⟩ := hy
  have m1 := fun f : Fin k → Test => semi_mono (Finset.subset_union_left (s₁ := s) (s₂ := s')) f
  have m2 := fun f : Fin k → Test => semi_mono (Finset.subset_union_right (s₁ := s) (s₂ := s')) f
  refine ⟨fun f hf η hη => ?_, C + C', add_nonneg hC hC', ?_⟩
  · filter_upwards [hx f hf (η / 2) (by positivity), hy f hf (η / 2) (by positivity)] with N h1 h2
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left (m1 f) hA, mul_le_mul_of_nonneg_left (m2 f) hA']
  · filter_upwards [hx', hy'] with N h1 h2 f hf
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [h1 f hf, h2 f hf, mul_le_mul_of_nonneg_left (m1 f) hC, mul_le_mul_of_nonneg_left (m2 f) hC']

theorem Bound.smul {Λ : Fam} {k : ℕ} {V W : Fin k → Label} {K : Fin k → Set E4} (hx : Bound Λ V K) (c : ℂ)
    (e : ∀ i N f, Λ i N k W f = c * Λ i N k V f) : Bound Λ W K := by
  obtain ⟨A, s, hA, hx⟩ := hx
  refine ⟨‖c‖ * A, s, by positivity, ?_⟩
  filter_upwards [hx] with i hx
  obtain ⟨hx, C, hC, hx'⟩ := hx
  refine ⟨fun f hf η hη => ?_, ‖c‖ * C, by positivity, ?_⟩
  · filter_upwards [hx f hf (η / (‖c‖ + 1)) (by positivity)] with N h1
    rw [e, norm_mul]
    have h2 : ‖c‖ * (η / (‖c‖ + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg c]
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg c)]
  · filter_upwards [hx'] with N h1 f hf
    rw [e, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 f hf) (norm_nonneg c)

/-- It is enough to have the bound for labels from a spanning set. -/
theorem bound_all {Λ : Fam} (hM : Multi Λ) {G : Set Label} (hG : Submodule.span ℂ G = ⊤) {k : ℕ} {K : Fin k → Set E4}
    (h : ∀ V : Fin k → Label, (∀ j, V j ∈ G) → Bound Λ V K) (V : Fin k → Label) : Bound Λ V K := by
  classical
  refine multi_ind (fun V => Bound Λ V K) G hG h ?_ ?_ ?_ V
  · exact fun V a => Bound.zero fun i N f => hM.zeroL i N k V f a
  · exact fun V a x y hx hy => Bound.add hx hy fun i N f => hM.addL i N k V f a x y
  · exact fun V a c x hx => Bound.smul hx c fun i N f => hM.smulL i N k V f a c x

theorem unit_of_box {k : ℕ} (r : ℕ) (f : Fin k → Test) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Fin k → Test, (∀ j, tsupport (g j) ⊆ tsupport (f j)) ∧ (∀ j, ∀ q ≤ r, SchwartzMap.seminorm ℂ 0 q (g j) ≤ 1) ∧
      ∀ (R : Renormalization tr) i N V, ‖R.corr i N V f‖ =
        (∏ j, ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ)) * ‖R.corr i N V g‖ := by
  set t : Fin k → ℝ := fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ with ht
  have h0 : ∀ j, 0 < t j := fun j => by have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j); simp only [t]; linarith
  refine ⟨fun j => ((t j)⁻¹ : ℂ) • f j, fun j => tsupport_smul_sub _ _, fun j q hq => ?_, fun R i N V => ?_⟩
  · rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (h0 j).le, inv_mul_le_one₀ (h0 j)]
    exact (le_norms hq _).trans (by simp only [t]; linarith)
  · have : f = fun j => (t j : ℂ) • (((t j)⁻¹ : ℂ) • f j) := by
      funext j
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (h0 j).ne'), one_smul]
    conv_lhs => rw [this]
    rw [corr_scale, norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (h0 j).le]

/-- Disjoint compact sets lie in one ball and have a positive distance. -/
theorem box_margin {k : ℕ} {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (hd : ∀ i j, i < j → Disjoint (K i) (K j)) :
    ∃ ρ ε : ℝ, 0 < ε ∧ (∀ j, K j ⊆ Metric.closedBall 0 ρ) ∧ ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, ε ≤ ‖x - y‖ := by
  classical
  choose ρ hρ using fun j => (hK j).isBounded.subset_closedBall 0
  obtain ⟨r, hr⟩ := (Set.finite_range ρ).bddAbove
  have : ∀ p : Fin k × Fin k, ∃ ε : ℝ, 0 < ε ∧ (p.1 < p.2 → ∀ x ∈ K p.1, ∀ y ∈ K p.2, ε ≤ ‖x - y‖) := fun p => by
    by_cases l : p.1 < p.2
    · obtain ⟨ε, h0, h⟩ := EMetric.exists_pos_forall_lt_edist (hK p.1) (hK p.2).isClosed (hd _ _ l)
      refine ⟨ε, by exact_mod_cast h0, fun _ x hx y hy => ?_⟩
      have := h x hx y hy
      rw [edist_nndist, ENNReal.coe_lt_coe] at this
      rw [← dist_eq_norm]
      exact_mod_cast this.le
    · exact ⟨1, one_pos, fun h => (l h).elim⟩
  choose ε h0 h using this
  obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, δ ≤ ε q := by
    rcases isEmpty_or_nonempty (Fin k × Fin k) with e | e
    · exact ⟨1, one_pos, fun q => (e.false q).elim⟩
    · obtain ⟨q, hq⟩ := Finite.exists_min ε
      exact ⟨ε q, h0 q, hq⟩
  exact ⟨r, δ, hδ, fun j => (hρ j).trans (Metric.closedBall_subset_closedBall (hr ⟨j, rfl⟩)),
    fun i j l x hx y hy => (hd (i, j)).trans (h (i, j) l x hx y hy)⟩

theorem boundA_G {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (h : Leaves R z D) {k : ℕ}
    (V : Fin k → Label) (hV : ∀ j, V j ∈ D.G) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (hd : ∀ i j, i < j → Disjoint (K i) (K j)) :
    Bound (famA R) V K := by
  classical
  obtain ⟨ρ, ε, hε, hb, hs⟩ := box_margin hK hd
  choose 𝓦 h1 h2 h3 using fun j => h.conventions.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  obtain ⟨M, r, hM, h⟩ := word_bounds h.grid h.conventions h.translation h.reflection h.filled h.mass 𝓥
    (fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj)
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) k ρ ε hε
  have unit : ∀ f, InBox K f → ∀ δ, 0 < δ → ∃ g : Fin k → Test, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (word V g) ∧
      ∀ i N, ‖R.corr i N V f‖ = (∏ j, ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ)) * ‖R.corr i N V g‖ := by
    intro f hf δ hδ
    obtain ⟨g, hg, hg1, hc⟩ := unit_of_box (tr := tr) r f hδ
    refine ⟨g, ⟨by simp [BoundsSplit.word], fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩, fun i N => hc R i N V⟩
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV𝓥 j
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact (hg j).trans ((hf j).trans (hb j))
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hg1 j
    · unfold BoundsSplit.word
      rw [List.pairwise_ofFn]
      exact fun i j l x hx y hy => hs i j l x (hf i (hg i hx)) y (hf j (hg j hy))
  refine ⟨M * (1 + M) ^ k, norms r, by positivity, ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp, M', hM', hu⟩ := hi
  constructor
  · intro f hf η hη
    obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (M * (1 + M) ^ k) hη
    obtain ⟨g, hw, hc⟩ := unit f hf δ hδ
    have : ∀ᶠ N in atTop, ∀ s ∈ (word V g).sublists.toFinset, ‖wordVal R z i N s‖ ≤ M :=
      (Finset.eventually_all _).2 fun s hs => hp s (hw.sublist (List.mem_sublists.1 (List.mem_toFinset.1 hs)))
    filter_upwards [this] with N hN
    have := corr_le R z i N V g hM fun s hs => hN s (List.mem_toFinset.2 (List.mem_sublists.2 hs))
    rw [famA, hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)
  · refine ⟨M' * (1 + M') ^ k, by positivity, ?_⟩
    filter_upwards [hu] with N hN f hf
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (M' * (1 + M') ^ k) hη
    obtain ⟨g, hw, hc⟩ := unit f hf δ hδ
    have := corr_le R z i N V g hM' fun s hs => hN s (hw.sublist hs)
    rw [famA, hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)

/-- **The estimate for A**, on every box with disjoint compact sides. OA Schedule limits §1, second item. -/
theorem boundA {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (h : Leaves R z D) {k : ℕ}
    (V : Fin k → Label) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (hd : ∀ i j, i < j → Disjoint (K i) (K j)) :
    Bound (famA R) V K :=
  bound_all (multiA R) h.conventions.span (fun V hV => boundA_G h V hV hK hd) V

end LatticeDag.Split
