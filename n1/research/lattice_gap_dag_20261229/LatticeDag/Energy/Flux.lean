import LatticeDag.Energy

/-!
# `BoxFlux` from the flux formula of the notes

`FluxFormula` is the formula at one fixed period, exact when the cutoff is removed, for the massless fields `D.R` of the notes and for labels
that depend on the period. `boxFlux_of_formula` carries it to the fields `P.R` and to one pair of labels `n.J`, `n.Jb`.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeDag.Energy

/-- `U i → V` in a space of labels of finite dimension. -/
def LabelLim (U : ℕ → Label) (V : Label) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Label) (c : ℕ → Fin m → ℂ), (∀ a, Tendsto (fun i => c i a) atTop (𝓝 0)) ∧ ∀ i, U i = V + ∑ a, c i a • W a

variable {tr : Trajectory}

/-- **Leaf. Core.** The Euclidean flux of `J̄` around `J` at a fixed large period, when the cutoff is removed, is `κ_i e_i t^μ ∫ g`.
In the notes `κ_i = -a_i`, where `a_i > 0` is the constant of the algebra in the box `i`: the flux is `m_i t^μ ∫ g` and `e_i = -m_i/a_i` (8), while
`e_i` is the derivative of `log (Z_P / Z_A)` by (13). `U i`, `Ub i` are the labels of the older currents in the coordinates of the newer
fields at the period `i`; they converge. The test functions are fixed before the period, so they lie inside the box for large periods: if `h` were 1 on the whole box, its derivative would vanish there and the flux would be 0.
Everything is at gluino mass 0, for the fields `D.R` of the notes. -/
def FluxFormula (D : Notes tr) (n : Names) : Prop :=
  ∃ (κ : ℕ → ℂ) (C : ℝ) (U Ub : ℕ → Fin 4 → Fin 2 → Label), (∀ i, ‖κ i‖ ≤ C) ∧
    (∀ μ α, LabelLim (fun i => U i μ α) (n.J μ α)) ∧ (∀ μ α, LabelLim (fun i => Ub i μ α) (n.Jb μ α)) ∧
    ∀ (μ : Fin 4) (α α' : Fin 2) (h g : Test), HasCompactSupport g → Plateau h g → ∀ᶠ i in atTop, ∀ (r e : ℝ), 0 < r →
      Tendsto (fun N => ratio (tr.size i N) (tr.β i N)) atTop (𝓝 r) → Tendsto (energy tr i) atTop (𝓝 e) →
        Tendsto (fun N => ∑ ν, D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h, g]) atTop (𝓝 (κ i * e * tm μ α α' * ∫ x, g x))

/-! ## Two fields -/

theorem expect_two {n : ℕ} [NeZero n] (β m : ℝ) {X Y : Config n → Obs n} (hX : X ∈ Compact.Good n) (hY : Y ∈ Compact.Good n)
    (h1 : expect β m (1 : Config n → Obs n) = 1) (x y : ℂ) (hx : x = expect β m X) (hy : y = expect β m Y) :
    expect β m ((X - x • 1) * (Y - y • 1)) = expect β m (X * Y) - x * y := by
  have g1 : (1 : Config n → Obs n) ∈ Compact.Good n := good_const 1
  have e : (X - x • 1) * (Y - y • 1) = X * Y - y • X - x • (Y - y • 1) := by
    rw [sub_mul, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  rw [e, expect_sub _ _ ((Compact.Good _).sub_mem (good_mul hX hY) ((Compact.Good _).smul_mem _ hX))
      ((Compact.Good _).sub_mem hY ((Compact.Good _).smul_mem _ g1)), expect_sub _ _ (good_mul hX hY) hX, expect_sub _ _ hY g1, h1, ← hx, ← hy]
  ring

theorem corr_two (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (V : Fin 2 → Label) (f : Fin 2 → Test) :
    R.corr i N V f = wordVal R z i N [(V 0, f 0), (V 1, f 1)] - wordVal R z i N [(V 0, f 0)] * wordVal R z i N [(V 1, f 1)] := by
  by_cases hv : vac tr i N = 0
  · have hd : denominator (n := tr.size i N) (tr.β i N) (tr.m i N) = 0 := hv
    unfold Renormalization.corr wordVal expect
    rw [hd, div_zero, div_zero, div_zero, div_zero, mul_zero, sub_zero]
  let A : Mark → Config (tr.size i N) → Obs (tr.size i N) := fun p => R.smear i N p.1 p.2 - z i N p.1 p.2 • 1
  have hA : ∀ p, A p ∈ Compact.Good _ := fun p =>
    (Compact.Good _).sub_mem (good_smear R i N _ _) ((Compact.Good _).smul_mem _ (good_const 1))
  let μ : Mark → ℂ := fun p => expect (tr.β i N) (tr.m i N) (R.smear i N p.1 p.2)
  have hw : ∀ w, wordVal R z i N w = expect (tr.β i N) (tr.m i N) (w.map A).prod := fun w => by
    unfold wordVal
    congr 1
    funext U
    rw [list_eval]
    simp only [wordObs, A, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have h1 : expect (tr.β i N) (tr.m i N) (1 : Config (tr.size i N) → Obs (tr.size i N)) = 1 := by
    have : wordVal R z i N [] = vac tr i N / vac tr i N := by
      unfold wordVal expect wordObs vac
      simp only [List.map_nil, List.prod_nil, berezin_one]
      rfl
    rw [div_self hv, hw] at this
    simpa using this
  have he : ∀ p, μ p - z i N p.1 p.2 = wordVal R z i N [p] := fun p => by
    rw [hw, List.map_singleton, List.prod_singleton]
    refine ((expect_sub (tr.β i N) (tr.m i N) (good_smear R i N p.1 p.2) (good_const 1) (z i N p.1 p.2)).trans ?_).symm
    refine (congrArg (fun t => expect (tr.β i N) (tr.m i N) (R.smear i N p.1 p.2) - z i N p.1 p.2 * t) h1).trans ?_
    rw [mul_one]
  have ha : ∀ p, wordVal R z i N [p] = expect (tr.β i N) (tr.m i N) (A p) := fun p => by
    rw [hw, List.map_singleton, List.prod_singleton]
  have e : ∀ j, R.field i N (V j) (f j) = A (V j, f j) - wordVal R z i N [(V j, f j)] • 1 := fun j => by
    rw [← he]
    funext U
    simp only [Renormalization.field, A, μ, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  have hc : R.corr i N V f = expect (tr.β i N) (tr.m i N) (R.field i N (V 0) (f 0) * R.field i N (V 1) (f 1)) := by
    unfold Renormalization.corr
    congr 1
    funext U
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, Pi.mul_apply]
    rfl
  rw [hc, e, e, expect_two _ _ (hA _) (hA _) h1 _ _ (ha _) (ha _), hw [(V 0, f 0), (V 1, f 1)], List.map_cons, List.map_singleton,
    List.prod_cons, List.prod_singleton]

/-! ## Uniform bound, and the comparison of `R` with the fields of the notes -/

/-- The two-point function of `R` is bounded, uniformly in the period, and its difference to that of the notes goes to 0 with the cutoff. -/
def Near (R : Renormalization tr) (D : Notes tr) (f : Fin 2 → Test) (V : Fin 2 → Label) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, (∀ᶠ N in atTop, ‖R.corr i N V f‖ ≤ A) ∧ Tendsto (fun N => R.corr i N V f - D.R.corr i N V f) atTop (𝓝 0)

theorem sep_dist {f g : Test} (hf : HasCompactSupport f) (d : Disjoint (tsupport f) (tsupport g)) :
    ∃ ε > 0, ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, ε ≤ ‖x - y‖ := by
  obtain ⟨ε, h0, h⟩ := EMetric.exists_pos_forall_lt_edist hf.isCompact (isClosed_tsupport g) d
  refine ⟨ε, by exact_mod_cast h0, fun x hx y hy => ?_⟩
  have := h x hx y hy
  rw [← dist_eq_norm, edist_dist] at *
  exact ((ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 this).le

theorem near_G {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (b : BoundsSplit.Leaves R z D) {f : Fin 2 → Test} (hf : Sp f)
    (V : Fin 2 → Label) (hV : ∀ j, V j ∈ D.G) : Near R D f V := by
  classical
  choose 𝓦 h1 h2 h3 using fun j => b.conventions.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  have h𝓥 : ∀ W ∈ 𝓥, W ∈ D.G := fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj
  obtain ⟨ε, hε, sep⟩ := sep_dist (hf.1 0) (hf.2 0 1 (by decide))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ := by
    obtain ⟨ρ, h⟩ := ((isCompact_iUnion fun j => (hf.1 j).isCompact).isBounded.subset_closedBall (0 : E4))
    exact ⟨ρ, fun j => (subset_iUnion (fun j => tsupport (f j)) j).trans h⟩
  obtain ⟨K, r, hK, hb⟩ := word_bounds b.grid b.conventions b.translation b.reflection b.filled b.mass 𝓥 h𝓥
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) 2 ρ ε hε
  obtain ⟨r', hm⟩ := b.mass 𝓥 2 ρ ε h𝓥 hε
  set R' := max r r'
  set t : Fin 2 → ℝ := fun j => (norms R').sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + 1 with ht
  have t0 : ∀ j, 0 < t j := fun j => by have := apply_nonneg ((norms R').sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j); simp only [t]; linarith
  let g : Fin 2 → Test := fun j => ((t j)⁻¹ : ℂ) • f j
  have hs : ∀ j, tsupport (g j) ⊆ tsupport (f j) := fun j => closure_mono fun x hx h => hx (by simp [g, h])
  have hg : f = fun j => (t j : ℂ) • g j := by
    funext j
    simp only [g]
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (t0 j).ne'), one_smul]
  have unit : UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) (BoundsSplit.word V g) :=
    { len := by simp [BoundsSplit.word]
      label := fun p hp => by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV𝓥 j
      supp := fun p hp => by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact (hs j).trans (hρ j)
      norm := fun p hp q hq => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        simp only [g]
        rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (t0 j).le, inv_mul_le_one₀ (t0 j)]
        exact (le_norms hq _).trans (by simp only [t]; linarith)
      sep := by
        unfold BoundsSplit.word
        rw [List.pairwise_ofFn]
        intro j j' hj x hx y hy
        have e0 : j = 0 := by omega
        have e1 : j' = 1 := by omega
        subst e0 e1
        exact sep x (hs 0 hx) y (hs 1 hy) }
  have ew : BoundsSplit.word V g = [(V 0, g 0), (V 1, g 1)] := by simp [BoundsSplit.word, List.ofFn_succ]
  have s1 : UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) [(V 0, g 0)] := unit.sublist (by rw [ew]; simp)
  have s2 : UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) [(V 1, g 1)] := unit.sublist (by rw [ew]; simp)
  rw [ew] at unit
  refine ⟨(∏ j, t j) * (K + K * K), mul_nonneg (Finset.prod_nonneg fun j _ => (t0 j).le) (by positivity), ?_⟩
  filter_upwards [hb, hm] with i hb hm
  have big : ∀ {w}, UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖wordVal R z i N w‖ ≤ K := fun hw =>
    hb.1 _ (hw.mono (le_max_left _ _) subset_rfl)
  have small : ∀ {w}, UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) w →
      Tendsto (fun N => wordVal R z i N w - wordVal D.R D.z i N w) atTop (𝓝 0) := fun {w} hw => by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hm (η / 2) (by positivity)] with N hN
    rw [dist_zero_right]
    linarith [hN w (hw.mono (le_max_right _ _) subset_rfl)]
  have sc : ∀ R₀ : Renormalization tr, ∀ N, R₀.corr i N V f = (∏ j, (t j : ℂ)) * R₀.corr i N V g := fun R₀ N => by
    conv_lhs => rw [hg]
    exact corr_scale R₀ i N V _ g
  have sc' : ∀ N, D.R.corr i N V f = (∏ j, (t j : ℂ)) * D.R.corr i N V g := fun N => by
    conv_lhs => rw [hg]
    exact corr_scale D.R i N V _ g
  constructor
  · filter_upwards [big unit, big s1, big s2] with N h0 h1 h2
    rw [sc, norm_mul, norm_prod, corr_two R z]
    have e : ∏ j, ‖(t j : ℂ)‖ = ∏ j, t j := Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (t0 j).le]
    rw [e]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h0 ?_)) (Finset.prod_nonneg fun j _ => (t0 j).le)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) hK
  · have bd : ∀ {w}, UnitWord 𝓥 2 R' ε (Metric.closedBall 0 ρ) w →
        IsBoundedUnder (· ≤ ·) atTop fun N => ‖wordVal R z i N w‖ := fun hw => ⟨K, eventually_map.2 (big hw)⟩
    have l1 := (small s1).zero_mul_isBoundedUnder_le (bd s2)
    have l2 := (small s2).zero_mul_isBoundedUnder_le (bd s1)
    have l3 := (small s1).mul (small s2)
    have l := (((small unit).sub (l1.add l2)).add l3).const_mul (∏ j, (t j : ℂ))
    simp only [mul_zero, add_zero, sub_zero] at l
    refine l.congr fun N => ?_
    rw [sc, sc', corr_two R z, corr_two D.R D.z]
    ring

theorem near_all {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (b : BoundsSplit.Leaves R z D) {f : Fin 2 → Test} (hf : Sp f) :
    ∀ V : Fin 2 → Label, Near R D f V := by
  classical
  refine multi_ind _ D.G b.conventions.span (near_G b hf) ?_ ?_ ?_
  · intro V a
    have h : ∀ {tr : Trajectory} (R : Renormalization tr) i N, R.corr i N (update V a 0) f = 0 := fun R i N => by
      have := corr_smul_left R i N V f a 0 0
      rwa [zero_mul, smul_zero] at this
    exact ⟨0, le_rfl, Eventually.of_forall fun i => ⟨Eventually.of_forall fun N => by rw [h, norm_zero], by simp [h]⟩⟩
  · rintro V a x y ⟨A, hA, hx⟩ ⟨A', hA', hy⟩
    refine ⟨A + A', add_nonneg hA hA', ?_⟩
    filter_upwards [hx, hy] with i hx hy
    constructor
    · filter_upwards [hx.1, hy.1] with N h1 h2
      rw [corr_add_left]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · have := hx.2.add hy.2
      rw [add_zero] at this
      refine this.congr fun N => ?_
      rw [corr_add_left, corr_add_left]; ring
  · rintro V a c x ⟨A, hA, hx⟩
    refine ⟨‖c‖ * A, by positivity, ?_⟩
    filter_upwards [hx] with i hx
    constructor
    · filter_upwards [hx.1] with N h1
      rw [corr_smul_left, norm_mul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
    · have := hx.2.const_mul c
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      rw [corr_smul_left, corr_smul_left]; ring

/-! ## Labels that converge -/

theorem up0 (V W x : Label) : update ![V, W] 0 x = ![x, W] := by ext j; fin_cases j <;> rfl
theorem up1 (V W x : Label) : update ![V, W] 1 x = ![V, x] := by ext j; fin_cases j <;> rfl

/-- The two-point function as a bilinear map. -/
def pair (R : Renormalization tr) (i N : ℕ) (f : Fin 2 → Test) : Label →ₗ[ℂ] Label →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun V W => R.corr i N ![V, W] f)
    (fun x y W => by have h := corr_add_left R i N ![0, W] f 0 x y; rwa [up0, up0, up0] at h)
    (fun c x W => by have h := corr_smul_left R i N ![0, W] f 0 c x; rwa [up0, up0] at h)
    (fun V x y => by have h := corr_add_left R i N ![V, 0] f 1 x y; rwa [up1, up1, up1] at h)
    (fun c V x => by have h := corr_smul_left R i N ![V, 0] f 1 c x; rwa [up1, up1] at h)

theorem tiny_sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℂ} (h : ∀ a ∈ s, Tiny (F a)) : Tiny fun i N => ∑ a ∈ s, F a i N := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ε hε; simp [hε]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem tiny_mul {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) {F : ℕ → ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ ≤ A) :
    Tiny fun i N => c i * F i N := fun ε hε => by
  have h1 : ∀ᶠ i in atTop, ‖c i‖ < ε / (A + 1) := (tendsto_zero_iff_norm_tendsto_zero.1 hc).eventually_lt_const (by positivity)
  filter_upwards [h1, hF] with i h1 h2
  filter_upwards [h2] with N h2
  rw [norm_mul]
  calc _ ≤ ‖c i‖ * A := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖c i‖ * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < ε / (A + 1) * (A + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

theorem Near.notes {R : Renormalization tr} {D : Notes tr} {f : Fin 2 → Test} {V : Fin 2 → Label} (h : Near R D f V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖D.R.corr i N V f‖ ≤ A := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A + 1, by linarith, h.mono fun i hi => ?_⟩
  filter_upwards [hi.1, (tendsto_zero_iff_norm_tendsto_zero.1 hi.2).eventually_lt_const one_pos] with N h1 h2
  have := norm_sub_norm_le (D.R.corr i N V f) (R.corr i N V f)
  rw [norm_sub_rev] at this
  linarith

theorem tiny_labels {R : Renormalization tr} {D : Notes tr} {f : Fin 2 → Test} (h : ∀ V, Near R D f V) {U U' : ℕ → Label} {V V' : Label}
    (hU : LabelLim U V) (hU' : LabelLim U' V') : Tiny fun i N => R.corr i N ![V, V'] f - D.R.corr i N ![U i, U' i] f := by
  obtain ⟨m, W, c, hc, e⟩ := hU
  obtain ⟨m', W', c', hc', e'⟩ := hU'
  have near : Tiny fun i N => R.corr i N ![V, V'] f - D.R.corr i N ![V, V'] f := fun ε hε => by
    obtain ⟨A, -, h⟩ := h ![V, V']
    exact h.mono fun i hi => (tendsto_zero_iff_norm_tendsto_zero.1 hi.2).eventually_lt_const hε
  have t1 : Tiny fun i N => ∑ a, c i a * D.R.corr i N ![W a, V'] f := tiny_sum _ fun a _ =>
    let ⟨_, hA, hb⟩ := (h ![W a, V']).notes; tiny_mul (hc a) hA hb
  have t2 : Tiny fun i N => ∑ a, c' i a * D.R.corr i N ![V, W' a] f := tiny_sum _ fun a _ =>
    let ⟨_, hA, hb⟩ := (h ![V, W' a]).notes; tiny_mul (hc' a) hA hb
  have t3 : Tiny fun i N => ∑ a, ∑ a', c' i a' * c i a * D.R.corr i N ![W a, W' a'] f := tiny_sum _ fun a _ => tiny_sum _ fun a' _ =>
    let ⟨_, hA, hb⟩ := (h ![W a, W' a']).notes
    tiny_mul (by simpa using (hc' a').mul (hc a)) hA hb
  refine (near.add ((t1.add (t2.add t3)).neg)).congr fun i N => ?_
  have p : ∀ x y, D.R.corr i N ![x, y] f = pair D.R i N f x y := fun _ _ => rfl
  rw [e, e']
  simp only [p, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc,
    Finset.sum_add_distrib]
  have sw : ∑ a, ∑ a', c' i a' * (c i a * pair D.R i N f (W a) (W' a')) = ∑ a', ∑ a, c' i a' * (c i a * pair D.R i N f (W a) (W' a')) := Finset.sum_comm
  rw [sw]
  ring

/-! ## The leaf -/

variable {P : Programme} {n : Names}

/-- **`BoxFlux` from the formula of the notes** and from the bounds of the words, which the root has already. -/
theorem boxFlux_of_formula {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (b : BoundsSplit.Leaves P.R z D) (h : FluxFormula D n) : BoxFlux P n := by
  obtain ⟨κ, C, U, Ub, hκ, hU, hUb, h⟩ := h
  refine ⟨κ, C, hκ, fun μ α α' h₁ g cg pl ε hε => ?_⟩
  have t : Tiny fun i N => ∑ ν, (P.R.corr i N ![n.Jb ν α', n.J μ α] ![partialT ν h₁, g] - D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h₁, g]) :=
    tiny_sum _ fun ν _ => tiny_labels (near_all b (separated cg pl ν)) (hUb ν α') (hU μ α)
  filter_upwards [h μ α α' h₁ g cg pl, t (ε / 2) (by positivity)] with i h t r e r0 hr he
  have l := h r e r0 hr he
  filter_upwards [t, (tendsto_iff_norm_sub_tendsto_zero.1 l).eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)] with N t l
  rw [Finset.sum_sub_distrib] at t
  have := norm_add_le (∑ ν, P.R.corr i N ![n.Jb ν α', n.J μ α] ![partialT ν h₁, g] - ∑ ν, D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h₁, g])
    (∑ ν, D.R.corr i N ![Ub i ν α', U i μ α] ![partialT ν h₁, g] - κ i * e * tm μ α α' * ∫ x, g x)
  rw [sub_add_sub_cancel] at this
  linarith

end LatticeDag.Energy
