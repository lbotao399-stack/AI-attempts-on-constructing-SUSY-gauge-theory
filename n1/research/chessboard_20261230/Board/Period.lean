import Board.Centre

/-!
# The bound of one word in the limit theory

First at each large period, in the limit of the cutoff, for the words of the notes (`period`). Then the mass of the trajectory, the mean values as
subtraction, and the limit of the period (`val_le`). The bound does not depend on the period.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

variable {T : Type}

/-- What is asked of the constants of the kinds, for cells of side `ℓ`. -/
structure Constants {tr : Trajectory} (D : Notes tr) (ℓ : ℝ) (κ : T → Kind) (C : T → ℝ) (K : T → ℕ) : Prop where
  lab : ∀ t, ∀ V ∈ (κ t).𝓥, V ∈ D.G
  theta : ∀ t μ, ∀ V ∈ (κ t).𝓥, D.θ μ V ∈ (κ t).𝓥
  eps : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1
  const : ∀ t, Const D (κ t).𝓥 (C t) (K t) (κ t).r
  factor : ∀ t, Real.exp (|C t| * ℓ ^ 4) * max 1 (|C t| / (κ t).ε ^ K t) ≤ (κ t).A

section period
variable {tr : Trajectory} {D : Notes tr} {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {m : ℕ}

theorem Constants.one_le {ℓ : ℝ} (h : Constants D ℓ κ C K) (t : T) : 1 ≤ (κ t).A :=
  (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg (abs_nonneg _) (by positivity))) (le_max_left _ _)).trans (h.factor t)

theorem period (hG : Grid D) (hC : Conventions D) (hT : SeamTranslation D) (hP : ReflectionPositive D) (hM : ManyFields D) [Finite T] (hm : 0 < m)
    (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, tr.side i = 2 * H * (2 * m * D.a₀)) (h : Constants D (2 * m * D.a₀) κ C K)
    {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word} (hw : Fits κ (2 * m * D.a₀) c τ w) :
    ∀ᶠ i in atTop, ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → ∀ u : Word, u.Sublist w →
      Tendsto (fun N => wordVal D.R D.z i N u) 𝒰 (𝓝 (lim D 𝒰 i u)) ∧ ‖lim D 𝒰 i u‖ ≤ (u.map fun p => (κ (τ (c p))).A).prod := by
  classical
  haveI := Fintype.ofFinite T
  have ha := hG.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ : 0 < 2 * m * D.a₀ := by positivity
  set ℓ := 2 * m * D.a₀ with hℓd
  let 𝓛 : Finset Label := Finset.univ.biUnion fun t => (κ t).𝓥
  have sub : ∀ t, (κ t).𝓥 ⊆ 𝓛 := fun t => Finset.subset_biUnion_of_mem (fun t => (κ t).𝓥) (Finset.mem_univ t)
  have h𝓛 : ∀ V ∈ 𝓛, V ∈ D.G := fun V hV => by obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hV; exact h.lab t V ht
  have hθ : ∀ μ, ∀ V ∈ 𝓛, D.θ μ V ∈ 𝓛 := fun μ V hV => by obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hV; exact sub t (h.theta t μ V ht)
  obtain ⟨C₀, K₀, r₀, h₀⟩ := exists_const hM 𝓛 h𝓛
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p ∈ w, ∀ μ, |c p μ| < n := by
    clear hw
    induction w with
    | nil => exact ⟨0, by simp⟩
    | cons p w ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ μ, (c p μ).natAbs ≤ b :=
        ⟨∑ μ, (c p μ).natAbs, fun μ => Finset.single_le_sum (f := fun μ => (c p μ).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)⟩
      refine ⟨n + b + 1, fun q hq μ => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · have h1 := hb μ
        have h2 := Int.ofNat_lt.2 (show (c q μ).natAbs < n + b + 1 by omega)
        rwa [← Int.abs_eq_natAbs] at h2
      · have := hn q hq μ; push_cast; omega
  filter_upwards [limits hC hT hP hM 𝓛 h𝓛 hθ, h₀ 𝓛 subset_rfl, eventually_all.2 fun t => h.const t 𝓛 (sub t), hcells,
    tr.side_lim.eventually_gt_atTop (2 * (n + 1) * ℓ)] with i h1 h2 h3 ⟨H, hH⟩ h5 𝒰 h𝒰 u hu
  obtain ⟨conv, hl⟩ := h1 𝒰 h𝒰
  have hHn : n + 1 < H := by
    rw [hH] at h5
    have := lt_of_mul_lt_mul_right h5 hℓ.le
    exact_mod_cast (by linarith : (n + 1 : ℝ) < H)
  have b : Setup D 𝓛 i H (fun w => ‖lim D 𝒰 i w‖) κ C K ℓ :=
    ⟨hl, h.theta, fun μ V hV => hC.theta_theta μ V (h𝓛 V hV), sub, hℓ, ⟨m, rfl⟩, hH, by omega, h.eps, fun t => h3 t 𝒰 h𝒰 conv, h.factor⟩
  obtain ⟨δ, hδ, hn', hle⟩ := b.word_le (h2 𝒰 h𝒰 conv) (hw.sublist hu) fun p hp => mem_grid.2 fun μ => by
    have := abs_lt.1 (hn p (hu.subset hp) μ); omega
  exact ⟨conv δ u hδ hn', hle⟩

end period

theorem prod_lt_prod_add {ι : Type*} {b : ι → ℝ} {η : ℝ} (hη : 0 < η) : ∀ {w : List ι}, w ≠ [] → (∀ p ∈ w, 0 ≤ b p) →
    (w.map b).prod < (w.map fun p => b p + η).prod := by
  intro w
  induction w with
  | nil => intro h; exact (h rfl).elim
  | cons p w ih =>
    intro _ h
    have hp := h p List.mem_cons_self
    have h' := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    rcases eq_or_ne w [] with rfl | hne
    · simp only [List.map_nil, List.prod_nil, mul_one]; linarith
    · have h1 := ih hne h'
      have h2 : 0 ≤ (w.map b).prod := prod_nonneg' h'
      nlinarith

theorem mem_unit {R : ℕ} {f : Test} {t : ℝ} (ht : t = (norms R).sup (schwartzSeminormFamily ℂ E4 ℂ) f + 1) :
    ∀ j ≤ R, SchwartzMap.seminorm ℂ 0 j (((t⁻¹ : ℝ) : ℂ) • f) ≤ 1 := fun j hj => by
  have h0 : 0 < t := by have := apply_nonneg ((norms R).sup (schwartzSeminormFamily ℂ E4 ℂ)) f; linarith
  rw [map_smul_eq_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_one₀ h0]
  exact (le_norms hj _).trans (by linarith)

/-- **The bound of one word in the limit.** -/
theorem val_le {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (L : Leaves P.R z D) (hT : SeamTranslation D) (hM : ManyFields D) [Finite T]
    {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {m : ℕ} (hm : 0 < m)
    (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀)) (h : Constants D (2 * m * D.a₀) κ C K)
    {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word} (hw : Fits κ (2 * m * D.a₀) c τ w)
    (ho : TimeOrdered fun j => (w.get j).2) (s : Selection P.R) :
    ‖val s.S w‖ ≤ (w.map fun p => 2 * (κ (τ (c p))).A).prod := by
  classical
  haveI := Fintype.ofFinite T
  let 𝓛 : Finset Label := Finset.univ.biUnion fun t => (κ t).𝓥
  have h𝓛 : ∀ V ∈ 𝓛, V ∈ D.G := fun V hV => by obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hV; exact h.lab t V ht
  obtain ⟨ρ, ε, hε, hball, hsep⟩ := Compact.margin ho
  obtain ⟨r, hr⟩ := L.mass 𝓛 w.length ρ ε h𝓛 hε
  let t : Mark → ℝ := fun p => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 + 1
  have t0 : ∀ p, 0 < t p := fun p => by have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) p.2; simp only [t]; linarith
  let σ : Mark → Mark := scaleM fun p => ((t p)⁻¹ : ℝ)
  have σs : ∀ p, tsupport (σ p).2 ⊆ tsupport p.2 := fun p => closure_mono fun x hx h => hx (by
    show (((t p)⁻¹ : ℝ) : ℂ) • p.2 x = 0
    rw [show p.2 x = 0 from h, smul_zero])
  let A : Mark → ℝ := fun p => (κ (τ (c p))).A
  have A1 : ∀ p, 1 ≤ A p := fun p => h.one_le _
  have hunit : UnitWord 𝓛 w.length r ε (Metric.closedBall 0 ρ) (w.map σ) := by
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hw.lab q hq⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, rfl⟩ := List.get_of_mem hq
      exact (σs _).trans (hball j)
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact mem_unit rfl
    · rw [List.pairwise_map, List.pairwise_iff_get]
      intro j j' hj x hx y hy
      have := hsep j j' hj x (σs _ hx) y (σs _ hy)
      refine le_trans ?_ (PiLp.norm_apply_le (x - y) 0)
      rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
      right; linarith
  obtain ⟨box, hbox⟩ := s.limit
  obtain ⟨h1, h2⟩ := hbox w.length (fun j => (w.get j).1) (fun j => (w.get j).2) ho
  refine le_of_tendsto h2.norm ?_
  filter_upwards [h1, s.hp.tendsto_atTop.eventually (period L.grid L.conventions hT L.reflection hM hm hcells h hw), s.hp.tendsto_atTop.eventually hr] with i h1 h3 h4
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (map s.c atTop)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ map s.c atTop := Ultrafilter.of_le _
  have h𝒰' : (𝒰 : Filter ℕ) ≤ atTop := h𝒰.trans s.hc.tendsto_atTop
  have h5 : Tendsto (fun N => corrW P.R (s.p i) N w) 𝒰 (𝓝 (box i w.length (fun j => (w.get j).1) fun j => (w.get j).2)) :=
    (tendsto_map'_iff.2 h1).mono_left h𝒰
  have key : ∀ η : ℝ, 0 < η → ‖box i w.length (fun j => (w.get j).1) fun j => (w.get j).2‖ ≤ (w.map fun p => 2 * (A p + t p * η)).prod := by
    intro η hη
    refine le_of_tendsto h5.norm ?_
    have h6 : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ u ∈ w.sublists.toFinset, ‖wordVal P.R z (s.p i) N (u.map σ)‖ ≤ (u.map fun p => (t p)⁻¹ * A p + η).prod := by
      refine (Finset.eventually_all _).2 fun u hu => ?_
      have hu : u.Sublist w := List.mem_sublists.1 (List.mem_toFinset.1 hu)
      rcases eq_or_ne u [] with rfl | hne
      · exact Eventually.of_forall fun N => by simpa using wordVal_nil _ _ _ _
      · obtain ⟨g1, g2⟩ := h3 𝒰 h𝒰' u hu
        have g3 : Tendsto (fun N => wordVal D.R D.z (s.p i) N (u.map σ)) 𝒰 (𝓝 ((u.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod * lim D 𝒰 (s.p i) u)) :=
          (g1.const_mul _).congr fun N => (wordVal_scale D.R (L.conventions.linear (s.p i) N) _ u).symm
        have g4 : Tendsto (fun N => wordVal P.R z (s.p i) N (u.map σ) - wordVal D.R D.z (s.p i) N (u.map σ)) 𝒰 (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro e he
          filter_upwards [h𝒰' (h4 (e / 2) (by positivity))] with N hN
          rw [dist_zero_right]
          have := hN (u.map σ) (hunit.sublist (hu.map σ)); linarith
        have g5 := g4.add g3
        simp only [sub_add_cancel, zero_add] at g5
        refine (g5.norm.eventually (gt_mem_nhds ?_)).mono fun N hN => hN.le
        refine lt_of_le_of_lt ?_ (prod_lt_prod_add hη hne fun p _ => mul_nonneg (inv_nonneg.2 (t0 p).le) (zero_le_one.trans (A1 p)))
        rw [norm_mul]
        have e1 : ∀ v : Word, ‖(v.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod‖ = (v.map fun p => (t p)⁻¹).prod := fun v => by
          induction v with
          | nil => simp
          | cons p v ih => rw [List.map_cons, List.prod_cons, norm_mul, ih, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (t0 p).le), List.map_cons, List.prod_cons]
        rw [e1, List.prod_map_mul]
        exact mul_le_mul_of_nonneg_left g2 (prod_nonneg' fun p _ => inv_nonneg.2 (t0 p).le)
    filter_upwards [h6] with N h6
    have g := corr_le_prod P.R z (s.p i) N σ (fun p => (t p)⁻¹ * A p + η) w
      (fun p _ => add_nonneg (mul_nonneg (inv_nonneg.2 (t0 p).le) (zero_le_one.trans (A1 p))) hη.le)
      fun u hu => h6 u (List.mem_toFinset.2 (List.mem_sublists.2 hu))
    rw [corrW_scale, norm_mul] at g
    have e2 : ∀ v : Word, (v.map t).prod * ‖(v.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod‖ = 1 := fun v => by
      induction v with
      | nil => simp
      | cons p v ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (t0 p).le)]
        calc _ = (t p * (t p)⁻¹) * ((v.map t).prod * ‖(v.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod‖) := by ring
          _ = 1 := by rw [ih, mul_inv_cancel₀ (t0 p).ne', one_mul]
    have g' := mul_le_mul_of_nonneg_left g (prod_nonneg' (w := w) fun p _ => (t0 p).le)
    rw [← mul_assoc, e2, one_mul, ← List.prod_map_mul] at g'
    refine g'.trans_eq (congrArg _ (List.map_congr_left fun p _ => ?_))
    have := (t0 p).ne'
    field_simp; ring
  have hc : Continuous fun η : ℝ => (w.map fun p => 2 * (A p + t p * η)).prod := by
    clear * -
    induction w with
    | nil => simpa using continuous_const
    | cons p w ih => simp only [List.map_cons, List.prod_cons]; exact (by fun_prop : Continuous fun η : ℝ => 2 * (A p + t p * η)).mul ih
  have h7 := ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono key : ∀ᶠ η in 𝓝[>] (0 : ℝ), _)
  simpa using h7

end Board
