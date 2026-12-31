import TargetReconstruction.WickClause.Words
import TargetReconstruction.ScalingClause.Euclid

/-! # The vectors of the connected two-point function

`vec T Ω g` is `φ(g)Ω` without its vacuum part. `exists_pair`: the connected two-point function of a Wightman theory is a `Pair`. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The complex conjugate test function. -/
def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap f
@[simp] theorem cj_apply (f : Test) (x : Space) : cj f x = conj (f x) := rfl
@[simp] theorem cj_cj (f : Test) : cj (cj f) = f := by ext x; simp
theorem tr_cj (a : Space) (f : Test) : tr a (cj f) = cj (tr a f) := by ext x; simp

/-- A test function with integral one. -/
theorem exists_unit : ∃ h : Test, HasCompactSupport h ∧ ∫ x, h x = 1 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have hs : HasCompactSupport fun x => ((b.normed volume x : ℝ) : ℂ) := b.hasCompactSupport_normed.comp_left ofReal_zero
  exact ⟨hs.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff_normed), hs,
    (integral_ofReal (𝕜 := ℂ) (f := b.normed volume)).trans (by rw [b.integral_normed]; simp)⟩

variable {T : QuantumTheory} {Ω : T.domain}

/-- `φ(g)Ω` without its vacuum part. -/
def vec (T : QuantumTheory) (Ω : T.domain) (g : Test) : T.domain :=
  T.field (.bilinear true) g Ω - ⟪(Ω : T.H), T.field (.bilinear true) g Ω⟫_ℂ • Ω

theorem vec_comb (hW : IsWightman T) (z : ℂ) (f g : Test) : vec T Ω (z • f + g) = z • vec T Ω f + vec T Ω g := by
  simp only [vec, hW.linear, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right]
  module

theorem vec_zero (hW : IsWightman T) : vec T Ω 0 = 0 := by
  have := vec_comb (Ω := Ω) hW 1 0 0
  simpa using this

theorem vec_smul (hW : IsWightman T) (z : ℂ) (f : Test) : vec T Ω (z • f) = z • vec T Ω f := by
  have := vec_comb (Ω := Ω) hW z f 0
  rwa [add_zero, vec_zero hW, add_zero] at this

theorem vec_add (hW : IsWightman T) (f g : Test) : vec T Ω (f + g) = vec T Ω f + vec T Ω g := by
  have := vec_comb (Ω := Ω) hW 1 f g
  rwa [one_smul, one_smul] at this

theorem adjoint_true (hW : IsWightman T) (f : Test) (ψ χ : T.domain) :
    ⟪(T.field (.bilinear true) (cj f) ψ : T.H), χ⟫_ℂ = ⟪(ψ : T.H), T.field (.bilinear false) f χ⟫_ℂ := by
  rw [hW.adjoint (.bilinear true) (cj f) f ψ χ fun x => by simp, Finset.sum_eq_single (.bilinear false)]
  · simp [conjugation]
  · intro m _ hm
    cases m with
    | bilinear u => cases u <;> simp_all [conjugation]
    | strength => simp [conjugation]
  · simp

theorem unit_vac (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) : ⟪(Ω : T.H), Ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hΩ, hW.vacuum_unit]; simp

theorem twoPoint_eq (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (f g : Test) :
    T.twoPoint Ω f g = ⟪(vec T Ω (cj f) : T.H), vec T Ω g⟫_ℂ := by
  have h1 := adjoint_true hW f Ω (T.field (.bilinear true) g Ω)
  have h2 := adjoint_true hW f Ω Ω
  simp only [QuantumTheory.twoPoint, vec, Submodule.coe_sub, Submodule.coe_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    unit_vac hW hΩ, inner_conj_symm, h1, h2]
  ring

theorem vec_move (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (a : Space) (g : Test) :
    T.poincare a 1 (vec T Ω g : T.H) = vec T Ω (tr a g) := by
  have h0 : T.poincare a 1 (Ω : T.H) = Ω := by rw [hΩ, hW.vacuum_invariant]
  have h1 := Wick.translate_field hW a (.bilinear true) g h0
  have h2 := (T.poincare a 1).inner_map_map (Ω : T.H) (T.field (.bilinear true) g Ω)
  rw [h0, h1] at h2
  simp only [vec, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, h0, h1, ← h2]
  rfl

/-- Matrix elements of `vec` are continuous functionals. -/
theorem exists_vec_clm (hW : IsWightman T) (ψ : T.domain) : ∃ w : Test →L[ℂ] ℂ, ∀ g, w g = ⟪(ψ : T.H), vec T Ω g⟫_ℂ := by
  refine ⟨⟨{ toFun := fun g => ⟪(ψ : T.H), vec T Ω g⟫_ℂ, map_add' := fun f g => ?_, map_smul' := fun z g => ?_ }, ?_⟩, fun g => rfl⟩
  · rw [vec_add hW, Submodule.coe_add, inner_add_right]
  · rw [vec_smul hW, Submodule.coe_smul, inner_smul_right]; rfl
  · change Continuous fun g => ⟪(ψ : T.H), vec T Ω g⟫_ℂ
    simp only [vec, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right]
    exact (hW.tempered _ _ _).sub ((hW.tempered _ _ _).mul continuous_const)

/-- The one-point functions are constant. -/
theorem exists_onePoint (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (l : Field) :
    ∃ c : ℂ, ∀ f, ⟪(Ω : T.H), T.field l f Ω⟫_ℂ = c * ∫ x, f x := by
  obtain ⟨h, -, h1⟩ := exists_unit
  have hl (z : ℂ) (f g : Test) : ⟪(Ω : T.H), T.field l (z • f + g) Ω⟫_ℂ = z * ⟪(Ω : T.H), T.field l f Ω⟫_ℂ + ⟪(Ω : T.H), T.field l g Ω⟫_ℂ := by
    rw [hW.linear, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right]
  have h0 : ⟪(Ω : T.H), T.field l 0 Ω⟫_ℂ = 0 := by have := hl 1 0 0; simpa using this
  let w : Test →L[ℂ] ℂ := ⟨{ toFun := fun f => ⟪(Ω : T.H), T.field l f Ω⟫_ℂ, map_add' := fun f g => by have := hl 1 f g; rwa [one_smul, one_mul] at this
                             map_smul' := fun z f => by have := hl z f 0; rwa [add_zero, h0, add_zero] at this }, hW.tempered l Ω Ω⟩
  have hw (a : Space) (f : Test) : w (tr a f) = w f := by
    have e0 : T.poincare a 1 (Ω : T.H) = Ω := by rw [hΩ, hW.vacuum_invariant]
    have h2 := (T.poincare a 1).inner_map_map (Ω : T.H) (T.field l f Ω)
    rw [e0, Wick.translate_field hW a l f e0] at h2
    exact h2
  refine ⟨w h, fun f => ?_⟩
  have := swap_tr w h f
  simp only [hw, integral_mul_const, h1, one_mul] at this
  rw [mul_comm]; exact this

theorem integral_one (H : Space → ℂ) : ∫ x : Fin 1 → Space, H (x 0) = ∫ x, H x :=
  (volume_preserving_funUnique (Fin 1) Space).integral_comp' (g := H)

/-- The continuation of a one-point function is constant. -/
theorem continued_one (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (l : Field) {c : ℂ}
    (hc : ∀ f, ⟪(Ω : T.H), T.field l f Ω⟫_ℂ = c * ∫ x, f x) (z : Fin 1 → Fin 4 → ℂ) : T.continued ![l] z = c := by
  have hz : z ∈ tube 1 := fun i j ij => absurd ij (by omega)
  refine sub_eq_zero.mp (Wick.tube_zero ((hW.analytic ![l]).sub (differentiableOn_const c)) (fun h _ => ?_) z hz)
  obtain ⟨b1, b2⟩ := hW.boundary ![l] h
  have hv : (⟨T.vacuum, hW.vacuum_mem⟩ : T.domain) = Ω := Subtype.ext hΩ.symm
  have e : ⟪T.vacuum, (T.word (List.ofFn fun j => (![l] j, h j)) ⟨T.vacuum, hW.vacuum_mem⟩ : T.H)⟫_ℂ = c * ∫ x, h 0 x := by
    rw [hv, ← hΩ, ← hc]; simp [QuantumTheory.word]
  rw [e] at b2
  have lim := b2.sub_const (c * ∫ x, h 0 x)
  rw [sub_self] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have i2 : Integrable fun x : Fin 1 → Space => h 0 (x 0) :=
    ((volume_preserving_funUnique (Fin 1) Space).integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) Space).measurableEmbedding).mpr
      ((h 0).integrable (μ := volume))
  simp only [Fin.prod_univ_one] at b1 ⊢
  change _ = ∫ x : Fin 1 → Space, h 0 (x 0) * (T.continued ![l] (shifted ε x) - c)
  simp only [mul_sub]
  rw [integral_sub (b1 ε hε) (i2.mul_const c), integral_mul_const, integral_one, mul_comm c]

theorem integrable_two {H : (Fin 2 → Space) → ℂ} (h : Integrable fun q : Space × Space => H ![q.1, q.2]) : Integrable H :=
  ((volume_preserving_finTwoArrow Space).symm.integrable_comp_emb (MeasurableEquiv.finTwoArrow (α := Space)).symm.measurableEmbedding).mp h

/-- The connected two-point function of a Wightman theory, and the Euclidean one as its continuation. -/
theorem exists_pair (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) : ∃ C, Pair (T.twoPoint Ω) C ∧ ∀ f g, Separated f g →
    euclideanTwoPoint T f g = ∫ y : Fin 2 → Space, f (y 0) * g (y 1) * C (euclidean y) := by
  obtain ⟨c₀, h₀⟩ := exists_onePoint hW hΩ (.bilinear false)
  obtain ⟨c₁, h₁⟩ := exists_onePoint hW hΩ (.bilinear true)
  have hv : (⟨T.vacuum, hW.vacuum_mem⟩ : T.domain) = Ω := Subtype.ext hΩ.symm
  let C₂ := T.continued ![.bilinear false, .bilinear true]
  have cW (f g : Test) (a : Space) : T.twoPoint Ω f (tr a g) = ⟪(vec T Ω (cj f) : T.H), T.poincare a 1 (vec T Ω g : T.H)⟫_ℂ := by
    rw [twoPoint_eq hW hΩ, vec_move hW hΩ]
  have prod (f g : Test) : ∫ q : Space × Space, f q.1 * g q.2 = (∫ x, f x) * ∫ x, g x := integral_prod_mul _ _
  have iprod (f g : Test) : Integrable fun q : Space × Space => f q.1 * g q.2 := (f.integrable (μ := volume)).mul_prod (g.integrable (μ := volume))
  refine ⟨fun z => C₂ z - c₀ * c₁, ⟨fun g => ?_, fun f => ?_, fun a f g => ?_, fun f g => ?_, fun f g q hq => ?_, ?_, fun f g => ?_⟩, fun f g hs => ?_⟩
  · refine ⟨⟨{ toFun := fun f => T.twoPoint Ω f g, map_add' := fun f f' => ?_, map_smul' := fun z f => ?_ }, ?_⟩, fun f => rfl⟩
    · have hl := hW.linear (.bilinear false) 1 f f'
      simp only [one_smul] at hl
      simp only [QuantumTheory.twoPoint, hl, Submodule.coe_add, inner_add_right]; ring
    · have hz (ψ : T.domain) : T.field (.bilinear false) 0 ψ = 0 := by have := hW.linear (.bilinear false) 1 0 0 ψ; simpa using this
      have hl := hW.linear (.bilinear false) z f 0
      simp only [add_zero, hz] at hl
      simp only [QuantumTheory.twoPoint, hl, Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring
    · exact (hW.tempered _ _ _).sub ((hW.tempered _ _ _).mul continuous_const)
  · obtain ⟨w, hw⟩ := exists_vec_clm (Ω := Ω) hW (vec T Ω (cj f))
    exact ⟨w, fun g => by rw [hw, twoPoint_eq hW hΩ]⟩
  · rw [cW, ← tr_cj, ← vec_move hW hΩ, LinearIsometryEquiv.inner_map_map, twoPoint_eq hW hΩ]
  · refine ⟨‖(vec T Ω (cj f) : T.H)‖ * ‖(vec T Ω g : T.H)‖, fun a => ?_⟩
    rw [cW]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · have hs := hW.spectrum q (fun p hp _ => by
      have := hq (WithLp.toLp 2 fun μ => metric μ * p μ) (by simpa [metric] using hp)
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      simp only
      congr 4
      simp [lorentzForm, PiLp.inner_apply, mul_comm]) (vec T Ω g)
    have cU : Continuous fun a : Space => T.poincare a 1 (vec T Ω g : T.H) := (hW.poincare_continuous _).comp (by fun_prop : Continuous fun a : Space => (a, (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    have iU : Integrable fun a : Space => q a • T.poincare a 1 (vec T Ω g : T.H) :=
      ((q.integrable (μ := volume)).norm.mul_const ‖(vec T Ω g : T.H)‖).mono' (q.continuous.smul cU).aestronglyMeasurable
        (Eventually.of_forall fun a => by rw [norm_smul, LinearIsometryEquiv.norm_map])
    have := integral_inner (𝕜 := ℂ) iU (vec T Ω (cj f) : T.H)
    rw [hs, inner_zero_right] at this
    simpa only [cW, inner_smul_right] using this
  · exact (hW.analytic _).sub (differentiableOn_const _)
  · obtain ⟨b1, b2⟩ := hW.boundary ![.bilinear false, .bilinear true] ![f, g]
    have e : ⟪T.vacuum, (T.word (List.ofFn fun j => (![Field.bilinear false, .bilinear true] j, ![f, g] j)) ⟨T.vacuum, hW.vacuum_mem⟩ : T.H)⟫_ℂ =
        ⟪(Ω : T.H), T.field (.bilinear false) f (T.field (.bilinear true) g Ω)⟫_ℂ := by
      rw [hv, ← hΩ]; simp [QuantumTheory.word]
    rw [e] at b2
    have lim := b2.sub_const ((c₀ * ∫ x, f x) * (c₁ * ∫ x, g x))
    rw [← h₀, ← h₁] at lim
    refine lim.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have b := b1 ε hε
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub] at b ⊢
    rw [integral_sub b ((integrable_two (iprod f g)).mul_const _), integral_mul_const, h₀, h₁,
      integral_two fun x : Fin 2 → Space => f (x 0) * g (x 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, prod]
    ring
  · have cK := continuous_kernel (f := f) (g := g) (hW.analytic ![.bilinear false, .bilinear true]) hs.2.2
    have ck := cK.comp (by fun_prop : Continuous fun z : Space × Space => (((0 : Space), (0 : Space)), z))
    simp only [Function.comp_def, eu_zero] at ck
    have ik := ck.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.intro (hs.1.isCompact.prod hs.2.1.isCompact) fun q hq => by
      rcases not_and_or.mp hq with h | h <;> simp [image_eq_zero_of_notMem_tsupport h])
    rw [euclideanTwoPoint]
    simp only [QuantumTheory.schwinger, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, timeFactor,
      mul_one, continued_one hW hΩ _ h₀, continued_one hW hΩ _ h₁, integral_mul_const, integral_one, mul_sub]
    rw [integral_two, integral_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_sub ik ((iprod f g).mul_const _), integral_mul_const, prod]
    ring

/-- The derivative in the direction `m`. -/
def der (m : Space) (g : Test) : Test := SchwartzMap.evalCLM ℂ Space ℂ m (SchwartzMap.fderivCLM ℂ Space ℂ g)
theorem der_apply (m : Space) (g : Test) (x : Space) : der m g x = fderiv ℝ g x m := rfl

theorem der_sum (a : Space) (g : Test) : der a g = ∑ μ, ((a μ : ℝ) : ℂ) • der (EuclideanSpace.single μ 1) g := by
  ext x
  have h : a = ∑ μ, a μ • (EuclideanSpace.single μ 1 : Space) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [der_apply]
  conv_lhs => rw [h, map_sum]
  simp [der_apply]

/-- **The vector of `g` is bounded by that of any `h` with integral one**, up to first derivatives of `g` times the size of the support of `h`. -/
theorem norm_vec_le (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (h g : Test) (h1 : ∫ x, h x = 1) :
    ‖(vec T Ω g : T.H)‖ ≤ (∫ x, ‖g x‖) * ‖(vec T Ω h : T.H)‖ +
      ∑ μ, (∫ x : Space, ‖h x‖ * |x μ|) * ‖(vec T Ω (der (EuclideanSpace.single μ 1) g) : T.H)‖ := by
  set v := vec T Ω g with hv
  set R := (∫ x, ‖g x‖) * ‖(vec T Ω h : T.H)‖ + ∑ μ, (∫ x : Space, ‖h x‖ * |x μ|) * ‖(vec T Ω (der (EuclideanSpace.single μ 1) g) : T.H)‖ with hR
  obtain ⟨w, hw⟩ := exists_vec_clm (Ω := Ω) hW v
  have nw (k : Test) : ‖w k‖ ≤ ‖(v : T.H)‖ * ‖(vec T Ω k : T.H)‖ := by rw [hw]; exact norm_inner_le_norm _ _
  have nt (a : Space) (k : Test) : ‖(vec T Ω (tr a k) : T.H)‖ = ‖(vec T Ω k : T.H)‖ := by rw [← vec_move hW hΩ, LinearIsometryEquiv.norm_map]
  have nd (a : Space) : ‖w g - w (tr a g)‖ ≤ ‖(v : T.H)‖ * ∑ μ, |a μ| * ‖(vec T Ω (der (EuclideanSpace.single μ 1) g) : T.H)‖ := by
    obtain ⟨F, hF, kF⟩ := exists_superposition (μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)) (fun _ => 1) (fun r : ℝ => r • a) continuous_const (by fun_prop)
      (fun k => (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc) (der a g)
    have : F = g - tr a g := by
      ext x
      have hd (r : ℝ) : HasDerivAt (fun r : ℝ => g (x - r • a)) (-(der a g (x - r • a))) r := by
        have h2 : HasDerivAt (fun r : ℝ => x - r • a) (-a) r := by simpa using ((hasDerivAt_id r).smul_const a).const_sub x
        have h3 := (g.hasFDerivAt (x - r • a)).comp_hasDerivAt r h2
        rw [map_neg] at h3; exact h3
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => hd r)
        ((by have := (der a g).continuous; fun_prop : Continuous fun r : ℝ => -(der a g (x - r • a))).intervalIntegrable _ _)
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at this
      rw [hF]
      simp only [one_mul]
      rw [neg_eq_iff_eq_neg.mp this]
      simp
    rw [← map_sub, ← this, ← kF]
    refine (norm_setIntegral_le_of_norm_le_const (C := ‖(v : T.H)‖ * ∑ μ, |a μ| * ‖(vec T Ω (der (EuclideanSpace.single μ 1) g) : T.H)‖) (by simp)
      fun r _ => ?_).trans_eq (by simp)
    rw [one_mul]
    refine (nw _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [nt, der_sum]
    have e : (vec T Ω (∑ μ, ((a μ : ℝ) : ℂ) • der (EuclideanSpace.single μ 1) g) : T.H) =
        ∑ μ, ((a μ : ℝ) : ℂ) • (vec T Ω (der (EuclideanSpace.single μ 1) g) : T.H) := by
      simp only [Fin.sum_univ_four, vec_add hW, vec_smul hW, Submodule.coe_add, Submodule.coe_smul]
    rw [e]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun μ _ => by rw [norm_smul, norm_real, Real.norm_eq_abs])
  have cw : Continuous fun a => w (tr a g) := w.continuous.comp (continuous_translate g)
  have iw : Integrable fun a => h a * w (tr a g) :=
    (h.integrable (μ := volume)).mul_bdd (c := ‖(v : T.H)‖ * ‖(v : T.H)‖) cw.aestronglyMeasurable (Eventually.of_forall fun a => (nw _).trans_eq (by rw [nt]))
  have im (μ : Fin 4) : Integrable fun a : Space => ‖h a‖ * |a μ| :=
    (h.integrable_pow_mul (volume : Measure Space) 1).mono' (by have := h.continuous; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun a => by
        rw [Real.norm_of_nonneg (by positivity), pow_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa using PiLp.norm_apply_le a μ) (norm_nonneg _))
  have split : w g = (∫ a, g a * w (tr a h)) + ∫ a, h a * (w g - w (tr a g)) := by
    simp only [mul_sub]
    rw [integral_sub ((h.integrable (μ := volume)).mul_const _) iw, integral_mul_const, h1, ← swap_tr w h g]; ring
  have b1 : ‖∫ a, g a * w (tr a h)‖ ≤ (∫ x, ‖g x‖) * (‖(v : T.H)‖ * ‖(vec T Ω h : T.H)‖) := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((g.integrable (μ := volume)).norm.mul_const _) (Eventually.of_forall fun a => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((nw _).trans_eq (by rw [nt])) (norm_nonneg _))
  have b2 : ‖∫ a, h a * (w g - w (tr a g))‖ ≤ ‖(v : T.H)‖ * ∑ μ, (∫ x : Space, ‖h x‖ * |x μ|) * ‖(vec T Ω (der (EuclideanSpace.single μ 1) g) : T.H)‖ := by
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun μ _ => (im μ).mul_const _, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun μ _ => (im μ).mul_const _).const_mul _) (Eventually.of_forall fun a => ?_)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (nd a) (norm_nonneg _)).trans_eq ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have sq : ‖w g‖ = ‖(v : T.H)‖ * ‖(v : T.H)‖ := by
    rw [hw, ← hv, inner_self_eq_norm_sq_to_K]; simp [sq]
  have fin : ‖(v : T.H)‖ * ‖(v : T.H)‖ ≤ ‖(v : T.H)‖ * R := by
    rw [← sq, split]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
    rw [hR]; ring
  rcases (norm_nonneg (v : T.H)).eq_or_lt with h0 | h0
  · rw [← h0, hR]; positivity
  · exact le_of_mul_le_mul_left fin h0

end
end TargetReconstruction.Scaling
