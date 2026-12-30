import LatticeDag.Split.Fields.Two

/-!
# The clause `bounded`, and `ReflectionPositivity`
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes MeasureTheory
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem size_shift (r : ℕ) (v : E4) (f : Test) : size r (shiftT v f) ≤ size r f := by
  unfold size
  gcongr
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun n hn => ?_
  have h : n.1 = 0 ∧ n.2 ≤ r := by
    simp only [norms, Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hn; omega
  obtain ⟨a, b⟩ := n
  obtain ⟨rfl, h⟩ := h
  exact (shiftT_norm v f b).trans (le_norms h f)

theorem sizes_nonneg (r : ℕ) (w : Word) : 0 ≤ (w.map fun p => size r p.2).prod :=
  List.prod_nonneg fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact (size_pos r p.2).le

theorem sizes_mv (r : ℕ) (v : E4) (w : Word) : ((mv v w).map fun p => size r p.2).prod ≤ (w.map fun p => size r p.2).prod := by
  induction w with
  | nil => simp [mv]
  | cons a w ih =>
    simp only [mv, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_le_mul (size_shift r v a.2) ih (sizes_nonneg r (mv v w)) (size_pos r a.2).le

/-- Bounds on the words bound the limit. The bound may depend on nothing but the sizes. -/
theorem limit_le (hA : Leaves R z D) (s : Selection R) {w : Word} (hw : Ordered w) {K : ℝ} (hK : 0 ≤ K) (r : ℕ)
    (h : ∀ᶠ i in atTop, ∀ t : Word, t.Sublist (w.map (unitM r)) → ∀ᶠ N in atTop, ‖wordVal D.R D.z i N t‖ ≤ K) :
    ‖val s.S w‖ ≤ (w.map fun p => size r p.2).prod * (K * (1 + K) ^ w.length) := by
  classical
  obtain ⟨ρ, ε, hε, tw⟩ := exists_tw hw
  obtain ⟨𝓦, h𝓦, hs⟩ := exists_stable hA.conventions (w.toFinset.biUnion fun p => (rep hA.conventions p.1).support) (fun v hv => by
    obtain ⟨p, -, h⟩ := Finset.mem_biUnion.1 hv; exact rep_gen hA.conventions p.1 v h)
  have lab : ∀ p ∈ w, (rep hA.conventions p.1).support ⊆ 𝓦 := fun p hp =>
    (Finset.subset_biUnion_of_mem (fun p : Mark => (rep hA.conventions p.1).support) (List.mem_toFinset.2 hp)).trans hs
  obtain ⟨box, hbox, hlim⟩ := iter_val s hw
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [hbox, s.hp.tendsto_atTop.eventually (cmp hA h𝓦 w.length ρ hε), s.hp.tendsto_atTop.eventually h] with i hb hc h
  have t1 : Tendsto (fun N => corrA D.R (s.p i) (s.c N) w) atTop (𝓝 (box i)) := by
    simpa using hb.sub ((hc w lab tw).comp s.hc.tendsto_atTop)
  refine le_of_tendsto t1.norm ?_
  have fin : ∀ᶠ N in atTop, ∀ t ∈ (w.map (unitM r)).sublists, ‖wordVal D.R D.z (s.p i) N t‖ ≤ K := by
    have : ∀ l : List Word, (∀ t ∈ l, ∀ᶠ N in atTop, ‖wordVal D.R D.z (s.p i) N t‖ ≤ K) → ∀ᶠ N in atTop, ∀ t ∈ l, ‖wordVal D.R D.z (s.p i) N t‖ ≤ K := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        filter_upwards [hl a (by simp), ih fun t ht => hl t (by simp [ht])] with N h1 h2 t ht
        rcases List.mem_cons.1 ht with rfl | ht
        exacts [h1, h2 t ht]
    exact this _ fun t ht => h t (List.mem_sublists.1 ht)
  filter_upwards [s.hc.tendsto_atTop.eventually fin] with N hN
  rw [corrA_unit D.R r, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (sizes_nonneg r w)
  · have : (w.map fun p => (size r p.2 : ℂ)).prod = (((w.map fun p => size r p.2).prod : ℝ) : ℂ) := by
      rw [← Complex.ofRealHom_eq_coe, map_list_prod, List.map_map]; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (sizes_nonneg r w)]
  · have e : w.map (unitM r) = BoundsSplit.word (k := (w.map (unitM r)).length) (fun j => ((w.map (unitM r)).get j).1) fun j => ((w.map (unitM r)).get j).2 := by
      exact ofFn_word _
    have := corr_le D.R D.z (s.p i) (s.c N) (k := (w.map (unitM r)).length) (fun j => ((w.map (unitM r)).get j).1) (fun j => ((w.map (unitM r)).get j).2) hK
      fun t ht => hN t (List.mem_sublists.2 (by rw [e]; exact ht))
    rw [← corrA_ofFn] at this
    rw [← ofFn_word (w.map (unitM r))] at this
    simpa using this

theorem mv_mv (v v' : E4) (l : Wd) : mv v (mv v' l) = mv (v' + v) l := by
  unfold mv
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [comp_apply]
  congr 1; ext x
  show p.2 (x - v - v') = p.2 (x - (v' + v))
  congr 1; abel

theorem far_ordered {u v : Wd} (h : Ordered (u ++ v)) {t : ℝ} (ht : 0 ≤ t) : Ordered (u ++ mv (t • e0) v) := by
  have h2 := List.pairwise_append.1 h.2
  have hv : Ordered v := ⟨fun p hp => h.1 p (List.mem_append_right _ hp), h2.2.1⟩
  have hm := mv_ordered hv (t • e0)
  refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨h2.1, hm.2, fun p hp q hq x hx y hy => ?_⟩⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h.1 p (List.mem_append_left _ hp), hm.1 p hp]
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have := h2.2.2 p hp q' hq' x hx _ (shiftT_supp hy)
    rw [PiLp.sub_apply, e0_zero] at this; linarith

/-- Generating labels: the bound for two groups does not depend on the distance. -/
theorem far_G (hA : Leaves R z D) (hS : SeamTranslation D) (hT : LatticeTranslation R) (s : Selection R) {u v : Wd} (h : Ordered (u ++ v))
    (hG : ∀ p ∈ u ++ v, p.1 ∈ D.G) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖val s.S (u ++ mv (t • e0) v)‖ ≤ C := by
  classical
  obtain ⟨𝓥, h𝓥, hs⟩ := exists_stable hA.conventions ((u ++ v).map Prod.fst).toFinset (fun V hV => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV); exact hG p hp)
  have lab : ∀ p ∈ u ++ v, p.1 ∈ 𝓥 := fun p hp => hs (List.mem_toFinset.2 (List.mem_map_of_mem hp))
  -- the margins
  obtain ⟨ρ₀, ε, hε, h1, h2⟩ := margin (ordered_tuple h)
  set ρ := max ρ₀ 0
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have sup : ∀ p ∈ u ++ v, tsupport p.2 ⊆ Metric.closedBall 0 ρ := fun p hp => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact (h1 i).trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have mar : (u ++ v).Pairwise fun p q => ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 + ε ≤ y 0 :=
    List.pairwise_iff_get.2 fun i j hij => h2 i j hij
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have marT : ∀ t : ℝ, 0 ≤ t → (u ++ mv (t • e0) v).Pairwise (Sep δ) := fun t ht => by
    have toSep : ∀ {p q : Mark}, (∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 + ε ≤ y 0) → Sep δ p q := fun h x hx y hy => by
      have := h x hx y hy
      refine (min_le_left ε 1).trans (le_trans ?_ (PiLp.norm_apply_le (x - y) 0))
      rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]; right; linarith
    obtain ⟨m1, m2, m3⟩ := List.pairwise_append.1 mar
    refine List.pairwise_append.2 ⟨m1.imp toSep, ?_, fun p hp q hq => ?_⟩
    · rw [mv, List.pairwise_map]
      refine m2.imp fun {p q} hpq => toSep fun x hx y hy => ?_
      have := hpq _ (shiftT_supp hx) _ (shiftT_supp hy)
      rw [PiLp.sub_apply, PiLp.sub_apply] at this; linarith
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      refine toSep fun x hx y hy => ?_
      have := m3 p hp q' hq' x hx _ (shiftT_supp hy)
      rw [PiLp.sub_apply, e0_zero] at this; linarith
  -- the cells
  obtain ⟨m, hm, hcells⟩ := hA.grid.cells (4 * (ρ + 1))
  have ha := hA.grid.pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; linarith
    · exact h
  set ℓ := 2 * (m : ℝ) * D.a₀ with hℓd
  have hℓ8 : 8 * (ρ + 1) < ℓ := by rw [hℓd]; linarith
  have hℓ : 0 < ℓ := by linarith
  set k := (u ++ v).length
  obtain ⟨K₁, r₁, hK₁, H1⟩ := two_cells hA hS h𝓥 k m hm0 hδ
  obtain ⟨K₂, r₂, hK₂, H2⟩ := ball_bound hA h𝓥 k (ρ + ℓ) hδ
  set r := max r₁ r₂
  set K := max K₁ K₂
  have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
  have lenT : ∀ t : ℝ, (u ++ mv (t • e0) v).length = k := fun t => by simp [mv, k]
  have labT : ∀ t : ℝ, ∀ p ∈ u ++ mv (t • e0) v, p.1 ∈ 𝓥 := fun t p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact lab p (List.mem_append_left _ hp)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact lab q (List.mem_append_right _ hq)
  have szT : ∀ t : ℝ, ((u ++ mv (t • e0) v).map fun p => size r p.2).prod ≤ ((u ++ v).map fun p => size r p.2).prod := fun t => by
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
    exact mul_le_mul_of_nonneg_left (sizes_mv r _ v) (sizes_nonneg r u)
  have cpos : 0 ≤ K * (1 + K) ^ k := by positivity
  refine ⟨((u ++ v).map fun p => size r p.2).prod * (K * (1 + K) ^ k), fun t ht => ?_⟩
  have hot := far_ordered h ht
  rcases lt_or_ge t ℓ with htl | htl
  · -- in one ball
    refine (limit_le hA s hot hK r ?_).trans (by rw [lenT]; exact mul_le_mul_of_nonneg_right (szT t) cpos)
    filter_upwards [H2] with i H2 w hw
    have gw : GW 𝓥 k (ρ + ℓ) δ (u ++ mv (t • e0) v) := by
      refine ⟨(lenT t).le, labT t, fun p hp x hx => ?_, marT t ht⟩
      rw [mem_closedBall_zero_iff]
      rcases List.mem_append.1 hp with hp | hp
      · have := mem_closedBall_zero_iff.1 (sup p (List.mem_append_left _ hp) hx); linarith
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have := mem_closedBall_zero_iff.1 (sup q (List.mem_append_right _ hq) (shiftT_supp hx))
        have h3 := norm_add_le (x - t • e0) (t • e0)
        rw [sub_add_cancel, norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_of_nonneg ht] at h3
        linarith
    exact (H2 _ (((gw.unit r).sublist hw).mono (le_max_right _ _) subset_rfl)).mono fun N hN => hN.trans (le_max_right _ _)
  · -- in two cells: first a translation that avoids the walls
    obtain ⟨n, τ, hτ1, hτ2, hn1, hn2, hn0⟩ : ∃ (n : ℤ) (τ : ℝ), ℓ / 8 ≤ τ ∧ τ ≤ ℓ - ℓ / 8 ∧ ℓ * n + ℓ / 8 ≤ t + τ ∧ t + τ ≤ ℓ * (n + 1) - ℓ / 8 ∧ 0 < n := by
      have f1 := Int.floor_le (t / ℓ)
      have f2 := Int.lt_floor_add_one (t / ℓ)
      rw [le_div_iff₀ hℓ] at f1
      rw [div_lt_iff₀ hℓ] at f2
      have f3 : 1 ≤ ⌊t / ℓ⌋ := Int.le_floor.2 (by rw [Int.cast_one, one_le_div hℓ]; exact htl)
      set n := ⌊t / ℓ⌋
      rcases le_or_gt t (ℓ * n + 5 * ℓ / 8) with h5 | h5
      · exact ⟨n, ℓ / 4, by linarith, by linarith, by linarith, by linarith, by omega⟩
      · refine ⟨n + 1, 3 * ℓ / 4, by linarith, by linarith, ?_, ?_, by omega⟩ <;> push_cast <;> linarith
    let y : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => if ν = 0 then τ else ℓ / 2
    have y0 : y 0 = τ := rfl
    have ys : ∀ ν, ν ≠ 0 → y ν = ℓ / 2 := fun ν hν => if_neg hν
    rw [← val_mv hA hT s hot y]
    have hmo := mv_ordered hot y
    have e : mv y (u ++ mv (t • e0) v) = mv y u ++ mv (t • e0 + y) v := by
      rw [← mv_mv]; simp [mv]
    have sz : ((mv y (u ++ mv (t • e0) v)).map fun p => size r p.2).prod ≤ ((u ++ v).map fun p => size r p.2).prod := (sizes_mv r _ _).trans (szT t)
    have ln : (mv y (u ++ mv (t • e0) v)).length = k := by rw [mv, List.length_map, lenT]
    refine (limit_le hA s hmo hK r ?_).trans (by rw [ln]; exact mul_le_mul_of_nonneg_right sz cpos)
    -- both groups are in cells
    have marY : (mv y (u ++ mv (t • e0) v)).Pairwise (Sep δ) := by
      rw [mv, List.pairwise_map]
      refine (marT t ht).imp fun {p q} hpq a ha b hb => ?_
      simpa using hpq _ (shiftT_supp ha) _ (shiftT_supp hb)
    have co : ∀ {p : Mark}, tsupport p.2 ⊆ Metric.closedBall 0 ρ → ∀ (y' : E4) (n : ℤ), (∀ ν, ν ≠ 0 → y' ν = ℓ / 2) →
        ℓ * n + ℓ / 8 ≤ y' 0 → y' 0 ≤ ℓ * (n + 1) - ℓ / 8 → tsupport (shiftT y' p.2) ⊆ cell ℓ δ (tc n) := by
      intro p hp y' n h1 h2 h3 x hx ν
      have := (PiLp.norm_apply_le (x - y') ν).trans (mem_closedBall_zero_iff.1 (hp (shiftT_supp hx)))
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at this
      by_cases h : ν = 0
      · subst h; simp only [tc, if_true]; constructor <;> linarith [this.1, this.2]
      · simp only [tc, if_neg h, Int.cast_zero, mul_zero, zero_add, mul_one]
        rw [h1 ν h] at this; constructor <;> linarith [this.1, this.2]
    have gu : ∀ {l : Word}, (∀ p ∈ l, p.1 ∈ 𝓥 ∧ tsupport p.2 ⊆ Metric.closedBall 0 ρ) → l.length ≤ k → ∀ (y' : E4) (n : ℤ), (mv y' l).Pairwise (Sep δ) → (∀ ν, ν ≠ 0 → y' ν = ℓ / 2) →
        ℓ * n + ℓ / 8 ≤ y' 0 → y' 0 ≤ ℓ * (n + 1) - ℓ / 8 → UnitWord 𝓥 k r₁ δ (cell ℓ δ (tc n)) ((mv y' l).map (unitM r)) := by
      intro l hl hlen y' n hs h1 h2 h3
      refine ⟨by simpa [mv] using hlen, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq; exact (hl q' hq').1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        refine (unitM_supp r q).trans ?_
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact co (hl q' hq').2 y' n h1 h2 h3
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact fun j hj => unitM_norm r q j (hj.trans (le_max_left _ _))
      · rw [List.pairwise_map]
        exact hs.imp fun {p q} hpq x hx y hy => hpq x (unitM_supp r p hx) y (unitM_supp r q hy)
    rw [e] at marY ⊢
    obtain ⟨m1, m2, -⟩ := List.pairwise_append.1 marY
    have gU := gu (l := u) (fun p hp => ⟨lab p (List.mem_append_left _ hp), sup p (List.mem_append_left _ hp)⟩) (by simp [k]) y 0 m1 ys
      (by rw [y0]; push_cast; linarith) (by rw [y0]; push_cast; linarith)
    have ty : ∀ ν, (t • e0 + y) ν = if ν = 0 then t + τ else ℓ / 2 := fun ν => by
      by_cases h : ν = 0
      · subst h; rw [PiLp.add_apply, e0_zero, y0]; rfl
      · rw [PiLp.add_apply, ys ν h, if_neg h]; simp [e0, h]
    have gV := gu (l := v) (fun p hp => ⟨lab p (List.mem_append_right _ hp), sup p (List.mem_append_right _ hp)⟩) (by simp [k]) (t • e0 + y) n m2
      (fun ν hν => by rw [ty, if_neg hν]) (by rw [ty, if_pos rfl]; exact hn1) (by rw [ty, if_pos rfl]; exact hn2)
    filter_upwards [hcells, H1, tr.side_lim.eventually_gt_atTop (2 * ((n + 1 : ℤ) : ℝ) * ℓ)] with i ⟨H, hH⟩ H1 hbig w hw
    rw [hH] at hbig
    have hHn : n + 1 < (H : ℤ) := by
      have : ((n + 1 : ℤ) : ℝ) < H := by
        by_contra hc
        push_neg at hc
        have := mul_le_mul_of_nonneg_right hc hℓ.le
        nlinarith
      exact_mod_cast this
    rw [List.map_append] at hw
    obtain ⟨w1, w2, rfl, hw1, hw2⟩ := List.sublist_append_iff.1 hw
    exact (H1 H (by omega) hH 0 n w1 w2 ⟨gU.sublist hw1, gV.sublist hw2, by omega, by omega, by omega, by omega, by omega⟩).mono fun N hN => hN.trans (le_max_left _ _)

/-- All labels, by linearity in each label. -/
theorem far (hA : Leaves R z D) (hS : SeamTranslation D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o)
    {u v : Wd} (h : Ordered (u ++ v)) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖val s.S (u ++ mv (t • e0) v)‖ ≤ C := by
  classical
  set a := u.length
  set b := v.length
  let f₁ : Fin a → Test := fun j => (u.get j).2
  let f₂ : Fin b → Test := fun j => (v.get j).2
  let F : ℝ → Fin (a + b) → Test := fun t => Fin.append f₁ fun j => shiftT (t • e0) (f₂ j)
  let U : (Fin (a + b) → Label) → Wd := fun V => List.ofFn fun j => (V (Fin.castAdd b j), f₁ j)
  let W : (Fin (a + b) → Label) → Wd := fun V => List.ofFn fun j => (V (Fin.natAdd a j), f₂ j)
  have e : ∀ V t, U V ++ mv (t • e0) (W V) = List.ofFn fun j => (V j, F t j) := fun V t => by
    simp only [U, W, mv, List.map_ofFn, F]
    rw [List.ofFn_add]
    congr 2
    · funext j; simp [Fin.append_left]
    · funext j; simp [Fin.append_right]
  let V₀ : Fin (a + b) → Label := Fin.append (fun j => (u.get j).1) fun j => (v.get j).1
  have eU : U V₀ = u := by
    conv_rhs => rw [ofFn_word u]
    simp only [U, V₀, Fin.append_left, f₁]; rfl
  have eW : W V₀ = v := by
    conv_rhs => rw [ofFn_word v]
    simp only [W, V₀, Fin.append_right, f₂]; rfl
  have mv0 : ∀ l : Wd, mv ((0 : ℝ) • e0) l = l := fun l => by
    unfold mv; refine (List.map_congr_left fun p _ => ?_).trans (List.map_id l)
    show (p.1, _) = p
    ext x
    · rfl
    · show p.2 (x - (0 : ℝ) • e0) = p.2 x; rw [zero_smul, sub_zero]
  have o0 : TimeOrdered (F 0) := by
    have h0 : Ordered (List.ofFn fun j => (V₀ j, F 0 j)) := by rw [← e, mv0, eU, eW]; exact h
    refine ⟨fun j => h0.1 (V₀ j, F 0 j) ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun i j hij => ?_⟩
    exact (List.pairwise_ofFn.1 h0.2) hij
  have oV : ∀ V, Ordered (U V ++ W V) := fun V => by
    have := tuple_ordered (V := V) o0
    rwa [← e, mv0] at this
  have oF : ∀ t : ℝ, 0 ≤ t → TimeOrdered (F t) := fun t ht => by
    have h0 := far_ordered (oV V₀) ht
    rw [e] at h0
    refine ⟨fun j => h0.1 (V₀ j, F t j) ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun i j hij => ?_⟩
    exact (List.pairwise_ofFn.1 h0.2) hij
  have key : ∀ (σ : Finset (Fin (a + b))) (V : Fin (a + b) → Label), (∀ j, j ∉ σ → V j ∈ D.G) → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖s.S (a + b) V (F t)‖ ≤ C := by
    intro σ
    induction σ using Finset.induction_on with
    | empty =>
      intro V hV
      obtain ⟨C, hC⟩ := far_G hA hS hT s (oV V) (by
        have := e V 0
        rw [mv0] at this
        rw [this]
        intro p hp
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        exact hV j (by simp))
      exact ⟨C, fun t ht => by have := hC t ht; rwa [e, val_ofFn] at this⟩
    | insert i σ hi ih =>
      intro V hV
      have : ∀ X ∈ Submodule.span ℂ D.G, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖s.S (a + b) (update V i X) (F t)‖ ≤ C := by
        intro X hX
        induction hX using Submodule.span_induction with
        | mem x hx =>
          refine ih _ fun j hj => ?_
          by_cases h : j = i
          · subst h; simpa using hx
          · rw [update_of_ne h]; exact hV j (by simp [h, hj])
        | zero => exact ⟨0, fun t ht => by rw [← slot_apply pt V (oF t ht), map_zero, norm_zero]⟩
        | add x y _ _ hx hy =>
          obtain ⟨C, hC⟩ := hx
          obtain ⟨C', hC'⟩ := hy
          refine ⟨C + C', fun t ht => ?_⟩
          rw [← slot_apply pt V (oF t ht), map_add, slot_apply, slot_apply]
          exact (norm_add_le _ _).trans (add_le_add (hC t ht) (hC' t ht))
        | smul c x _ hx =>
          obtain ⟨C, hC⟩ := hx
          refine ⟨‖c‖ * C, fun t ht => ?_⟩
          rw [← slot_apply pt V (oF t ht), map_smul, slot_apply, norm_smul]
          exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
      have := this (V i) (by rw [hA.conventions.span]; trivial)
      rwa [update_eq_self] at this
  obtain ⟨C, hC⟩ := key Finset.univ V₀ (by simp)
  refine ⟨C, fun t ht => ?_⟩
  have := hC t ht
  rwa [← val_ofFn s.S, ← e, eU, eW] at this

theorem moved_mv {y : E4} {l l' : Wd} (h : Moved y l l') : l' = mv y l := by
  unfold Moved at h
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [ih, mv, mv, List.map_cons]
    congr 1
    refine Prod.ext h.1 ?_
    ext x
    have := h.2 (x - y)
    rwa [sub_add_cancel] at this

theorem c_bounded (hA : Leaves R z D) (hS : SeamTranslation D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o)
    (adj : ∀ V, D.θ 0 V - o.star V ∈ null G) (F F' : Wd) (Ft : ℝ → Wd) (hF : Positive F) (h' : Reflected o F F') (ht : ∀ t ≥ 0, Moved (t • e0) F (Ft t)) :
    ∃ C : ℝ, ∀ t ≥ 0, ‖val s.S (F' ++ Ft t)‖ ≤ C := by
  have ho := tM_ordered hA.conventions hF hF
  obtain ⟨C, hC⟩ := far hA hS hT s pt ho
  refine ⟨C, fun t h0 => ?_⟩
  rw [moved_mv (ht t h0)]
  have := hC t h0
  rwa [val_mod pt (far_ordered ho h0) (List.rel_append (refl_mod hA.conventions adj h') (List.forall₂_same.2 fun p _ => ⟨by simp, rfl⟩))] at this

/-- **Reflection positivity is no core leaf.** It follows from the estimates of `Leaves`, the translations of the lattice, the statement that the
reflection of the notes is the adjoint, and the leaves `PointFunctions` and `Rotations`, which are used only for the meaning of "null". -/
theorem reflectionPositivity {P : Programme} {E : Euclid P} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Leaves P.R z D) (hS : SeamTranslation D)
    (hT : LatticeTranslation P.R) (adj : AdjointIsReflection E D) (pt : PointFunctions P E) (rot : Rotations P E) : ReflectionPositivity P E := fun s =>
  { positive := c_positive hA s (pt s) (adj s)
    real := c_real hA hT s (pt s) (adj s)
    bounded := c_bounded hA hS hT s (pt s) (adj s)
    null_star := c_null_star hA hT s (pt s) (adj s) (rot s)
    star_star := c_star_star hA hT s (pt s) (adj s) (rot s) }

end LatticeDag.Split
