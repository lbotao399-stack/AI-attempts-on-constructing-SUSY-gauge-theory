import GoT.Compat
import GoT.Defs
import GoT.Lib.Terms

/-!
# Test functions, symbols, smeared translations and the bands `low E`

Every Schwartz symbol comes from a test function (`ofSym`). `smear U f` is `∫ f(x) U(x) dx` as a
bounded operator; on `low E` it depends only on the symbol near `{p 0 ≤ E}`. From the proof of `LowEnergy`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform Convolution
  GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Band

open PoincareRep

/-! ## Symbols and test functions -/

/-- The factor between `(p⁰, p)` and the frequency of Mathlib's Fourier transform. -/
def fac (i : Fin 4) : ℝ := if i = 0 then -(2 * Real.pi)⁻¹ else (2 * Real.pi)⁻¹

theorem fac_ne (i : Fin 4) : fac i ≠ 0 := by
  unfold fac; split_ifs <;> simp [Real.pi_ne_zero]

/-- `p ↦ (-p⁰, p) / 2π`. -/
def freq : E4 ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (WithLp.equiv 2 _).symm fun i => fac i * p i
      invFun := fun p => (WithLp.equiv 2 _).symm fun i => (fac i)⁻¹ * p i
      map_add' := fun p q => by ext i; simp [mul_add]
      map_smul' := fun c p => by ext i; simp [mul_left_comm]
      left_inv := fun p => by ext i; simp [fac_ne]
      right_inv := fun p => by ext i; simp [fac_ne] }

theorem freq_apply (p : E4) (i : Fin 4) : freq p i = fac i * p i := rfl

theorem symbol_eq_fourier (f : Test) (p : E4) : symbol f p = 𝓕 f (freq p) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', symbol]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  rw [mul_comm I]
  congr 2
  have pi := Real.pi_ne_zero
  simp only [PiLp.inner_apply, freq_apply, fac, Fin.sum_univ_succ (n := 3), RCLike.inner_apply,
    conj_trivial, Fin.succ_ne_zero, if_true, if_false]
  rw [mul_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · field_simp <;> ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    field_simp <;> ring

/-- The symbol as a Schwartz function. -/
def sym (f : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq (𝓕 f)

theorem coe_sym (f : Test) : (sym f : E4 → ℂ) = symbol f :=
  funext fun p => (symbol_eq_fourier f p).symm

/-- The test function with a given Schwartz symbol. -/
def ofSym (s : Test) : Test := 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm s)

@[simp] theorem sym_ofSym (s : Test) : sym (ofSym s) = s := by
  ext p; simp [sym, ofSym]

@[simp] theorem ofSym_sym (s : Test) : ofSym (sym s) = s := by
  have : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq (𝓕 s)) = 𝓕 s := by
    ext p; simp
  rw [ofSym, sym, this, FourierTransform.fourierInv_fourier_eq]

@[simp] theorem symbol_ofSym (s : Test) : symbol (ofSym s) = s := by rw [← coe_sym, sym_ofSym]

/-- A test function is determined by its symbol. -/
theorem symbol_inj {f g : Test} (h : symbol f = symbol g) : f = g := by
  rw [← ofSym_sym f, ← ofSym_sym g]
  congr 1
  exact DFunLike.coe_injective (by show ⇑(sym f) = ⇑(sym g); rw [coe_sym, coe_sym, h])

/-- Convolution of test functions. -/
def conv (f g : Test) : Test := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g

theorem symbol_conv (f g : Test) (p : E4) : symbol (conv f g) p = symbol f p * symbol g p := by
  simp [symbol_eq_fourier, conv, SchwartzMap.fourier_convolution]

theorem conv_comm (f g : Test) : conv f g = conv g f :=
  symbol_inj (funext fun p => by rw [symbol_conv, symbol_conv, mul_comm])

theorem symbol_sub (f g : Test) (p : E4) : symbol (f - g) p = symbol f p - symbol g p := by
  have h : 𝓕 (f - g) = 𝓕 f - 𝓕 g := map_sub (FourierTransform.fourierCLM ℂ Test) f g
  rw [symbol_eq_fourier, symbol_eq_fourier, symbol_eq_fourier, h, GoT.sub_apply]

/-- The symbol of `-∂_μ f` is `i p⁰ f̂` for `μ = 0` and `-i p_k f̂` for `μ = k`. -/
theorem symbol_deriv (f : Test) (μ : Fin 4) (p : E4) :
    symbol (-∂_{EuclideanSpace.single μ (1 : ℝ)} f) p =
      (if μ = 0 then I else -I) * p μ * symbol f p := by
  have g : (fun x : E4 => ⟪x, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ).HasTemperateGrowth := by
    fun_prop
  have e : symbol (-∂_{EuclideanSpace.single μ (1 : ℝ)} f) p =
      -symbol (∂_{EuclideanSpace.single μ (1 : ℝ)} f) p := by
    rw [← coe_sym, ← coe_sym]; simp [sym, FourierTransform.fourier_neg, GoT.neg_apply]
  rw [e, symbol_eq_fourier, symbol_eq_fourier, SchwartzMap.fourier_lineDerivOp_eq]
  have pi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [GoT.smul_apply, SchwartzMap.smulLeftCLM_apply_apply g]
  simp only [EuclideanSpace.inner_single_right, freq_apply, fac]
  split_ifs with h <;> simp <;> field_simp <;> ring

/-! ## Cutoffs -/

/-- A smooth step in the energy: zero for `p⁰ ≤ a` and one for `b ≤ p⁰`. -/
theorem exists_step {a b : ℝ} (h : a < b) : ∃ θ : E4 → ℝ, θ.HasTemperateGrowth ∧
    (∀ p, 0 ≤ θ p ∧ θ p ≤ 1) ∧ (∀ p, p 0 ≤ a → θ p = 0) ∧ ∀ p, b ≤ p 0 → θ p = 1 := by
  let σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a))
  have hab : 0 < b - a := sub_pos.mpr h
  have sm : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have lo (t) (ht : t ≤ a) : σ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hab.le)
  have hi (t) (ht : b ≤ t) : σ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hab).mpr (by linarith))
  have cs : HasCompactSupport (fderiv ℝ σ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have : σ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using lo s (le_of_lt hs)
      rw [this.fderiv_eq]; simp
    · have : σ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using hi s (le_of_lt hs)
      rw [this.fderiv_eq]; simp
  have tg : σ.HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.of_fderiv
      (cs.hasTemperateGrowth (sm.fderiv_right (m := ∞) (by simp))) (sm.differentiable (by simp))
      (k := 0) (C := 1) fun t => ?_
    simp only [pow_zero, mul_one, Real.norm_eq_abs, σ]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine ⟨fun p => σ (p 0), tg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasTemperateGrowth,
    fun p => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun p => lo _, fun p => hi _⟩

/-- A smooth cutoff between a compact set and an open neighbourhood. -/
theorem exists_cutoff {K W : Set E4} (hK : IsCompact K) (hW : IsOpen W) (h : K ⊆ W) :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ W ∧ (∀ᶠ p in 𝓝ˢ K, χ p = 1) ∧
      ∀ p, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ χ p = r := by
  obtain ⟨L, cL, KL, LW⟩ := exists_compact_between hK hW h
  obtain ⟨f, f1, f0, fr⟩ := exists_smooth_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E4) hK.isClosed KL
  have sL : tsupport (f : E4 → ℝ) ⊆ L := by
    refine closure_minimal (fun p hp => ?_) cL.isClosed
    by_contra hpL
    exact hp (f0 p hpL)
  have cs : HasCompactSupport (f : E4 → ℝ) := cL.of_isClosed_subset (isClosed_tsupport _) sL
  have cs' : HasCompactSupport fun p => ((f p : ℝ) : ℂ) :=
    cs.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have sm : ContDiff ℝ ∞ fun p => ((f p : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp f.contMDiff.contDiff
  refine ⟨cs'.toSchwartzMap sm, cs', ?_, ?_, fun p => ⟨f p, (fr p).1, (fr p).2, rfl⟩⟩
  · refine (closure_mono (fun p hp => ?_)).trans (sL.trans LW)
    intro h0
    exact hp (by simp [h0])
  · filter_upwards [f1] with p hp
    simp [hp]

/-- The part of the closed forward cone below an energy is compact. -/
theorem isCompact_cone_le (E : ℝ) : IsCompact (forwardCone ∩ {p | p 0 ≤ E}) := by
  have co (i : Fin 4) : Continuous fun p : E4 => p i := by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine ((isClosed_le continuous_const (co 0)).inter
      (isClosed_le ?_ ((co 0).pow 2))).inter (isClosed_le (co 0) continuous_const)
    exact continuous_finset_sum _ fun k _ => (co _).pow 2
  · refine (Metric.isBounded_closedBall (x := (0 : E4)) (r := 2 * |E|)).subset ?_
    rintro p ⟨⟨h0, h1⟩, hE⟩
    rw [mem_closedBall_zero_iff]
    have e : ‖p‖ ^ 2 = p 0 ^ 2 + spaceSq p := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [spaceSq]
    have a : p 0 ≤ |E| := le_trans hE (le_abs_self E)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [abs_nonneg E]

theorem abs_le_of_cone {p : E4} (h : p ∈ forwardCone) (μ : Fin 4) : |p μ| ≤ p 0 := by
  refine Fin.cases (abs_of_nonneg h.1).le (fun k => ?_) μ
  refine abs_le_of_sq_le_sq ?_ h.1
  exact (Finset.single_le_sum (f := fun k : Fin 3 => p k.succ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans h.2

/-! ## Smeared translations -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

/-- `∫ f(x) U(x) dx` as an operator. -/
def smear (f : Test) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, f x • U.trans x v
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (U.smear_integrable f v) (U.smear_integrable f w)
      map_smul' := fun c v => by
        simp only [map_smul, smul_comm _ c, RingHom.id_apply]
        exact integral_smul _ _ }
    (∫ x, ‖f x‖) fun v => by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp [norm_smul, integral_mul_const]

theorem smear_apply (f : Test) (v : H) : smear U f v = ∫ x, f x • U.trans x v := rfl

theorem smear_sub (f g : Test) (v : H) : smear U (f - g) v = smear U f v - smear U g v := by
  simp only [smear_apply, GoT.sub_apply, sub_smul]
  exact integral_sub (U.smear_integrable f v) (U.smear_integrable g v)

theorem smear_add (f g : Test) (v : H) : smear U (f + g) v = smear U f v + smear U g v := by
  simp only [smear_apply, GoT.add_apply, add_smul]
  exact integral_add (U.smear_integrable f v) (U.smear_integrable g v)

theorem smear_smul (c : ℂ) (f : Test) (v : H) : smear U (c • f) v = c • smear U f v := by
  simp only [smear_apply, GoT.smul_apply, smul_assoc]
  exact integral_smul _ _

theorem mem_low {E : ℝ} {v : H} : v ∈ U.low E ↔
    ∀ f : Test, Disjoint (tsupport (symbol f)) {p | p 0 ≤ E} → smear U f v = 0 := Iff.rfl

/-- Translating a smeared vector translates the test function. -/
theorem trans_smear [CompleteSpace H] (f : Test) (v : H) (x : E4) :
    U.trans x (smear U f v) = ∫ y, f (y - x) • U.trans y v := by
  have c := (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (U.smear_integrable f v)
  have c' : ∫ y, U.trans x (f y • U.trans y v) = U.trans x (∫ y, f y • U.trans y v) := c
  rw [smear_apply, ← c', ← integral_sub_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, ← U.trans_add, add_sub_cancel]

theorem smear_trans [CompleteSpace H] (f : Test) (v : H) (x : E4) :
    smear U f (U.trans x v) = U.trans x (smear U f v) := by
  have c := (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (U.smear_integrable f v)
  have c' : ∫ y, U.trans x (f y • U.trans y v) = U.trans x (∫ y, f y • U.trans y v) := c
  rw [smear_apply, smear_apply, ← c']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, ← U.trans_add, add_comm]

/-- The functional calculus is multiplicative. -/
theorem smear_conv [CompleteSpace H] (f g : Test) (v : H) : smear U (conv f g) v = smear U f (smear U g v) := by
  have int : Integrable (Function.uncurry fun (z t : E4) => (f t * g (z - t)) • U.trans z v)
      ((volume : Measure E4).prod volume) := by
    have a := (f.integrable (μ := volume)).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      (g.integrable (μ := volume))
    exact a.smul_bdd ‖v‖ ((U.trans_continuous v).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  calc smear U (conv f g) v = ∫ z, ∫ t, (f t * g (z - t)) • U.trans z v := by
        rw [smear_apply]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [conv, SchwartzMap.convolution_apply, convolution, ContinuousLinearMap.mul_apply']
        exact (integral_smul_const _ _).symm
    _ = ∫ t, ∫ z, (f t * g (z - t)) • U.trans z v := integral_integral_swap int
    _ = _ := by
        rw [smear_apply U f]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [MulAction.mul_smul, trans_smear]
        exact integral_smul (f t) _

theorem smear_comm [CompleteSpace H] (f g : Test) (v : H) :
    smear U f (smear U g v) = smear U g (smear U f v) := by
  rw [← smear_conv, conv_comm, smear_conv]

/-- Approximate identity: a vector killed by all smears is zero. -/
theorem eq_zero_of_smear [CompleteSpace H] {v : H} (h : ∀ f, smear U f v = 0) : v = 0 := by
  by_contra hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have c : Continuous fun x => U.trans (-x) v := (U.trans_continuous v).comp continuous_neg
  have z : U.trans 0 v = v := by
    have := U.trans_add 0 0 v
    rw [add_zero] at this
    exact ((U.trans 0).injective this).symm
  obtain ⟨r, hr, b⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0)) (‖v‖ / 2) (by linarith)
  let φ : ContDiffBump (0 : E4) := ⟨r / 2, r, by linarith, by linarith⟩
  have sm : ContDiff ℝ ∞ fun x => ((φ.normed volume x : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp φ.contDiff_normed
  have cs : HasCompactSupport fun x => ((φ.normed volume x : ℝ) : ℂ) :=
    φ.hasCompactSupport_normed.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have k := φ.dist_normed_convolution_le (μ := volume) (x₀ := 0) (ε := ‖v‖ / 2)
    c.aestronglyMeasurable fun x hx => (b hx).le
  have e : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => U.trans (-x) v) 0 =
      smear U (cs.toSchwartzMap sm) v := by
    rw [smear_apply, convolution]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp
  rw [e, h, neg_zero, z, dist_zero_left] at k
  linarith

theorem eq_of_smear [CompleteSpace H] {v w : H} (h : ∀ f, smear U f v = smear U f w) : v = w :=
  sub_eq_zero.mp (eq_zero_of_smear U fun f => by rw [map_sub, h, sub_self])

/-! ## Smooth vectors -/

/-- Bound on the derivative of a test function, uniform for shifts in a unit ball. -/
theorem fderiv_bound (f : Test) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ x y : E4, ‖x - x₀‖ ≤ 1 →
    ‖fderiv ℝ f (y - x)‖ ≤ C * (1 + ‖y - x₀‖) ^ (-5 : ℝ) := by
  let S := 2 ^ 5 * (Finset.Iic ((5, 1) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hS : 0 ≤ S := by positivity
  refine ⟨2 ^ 5 * S, by positivity, fun x₀ x y hx => ?_⟩
  have a := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 1)) (k := 5) (n := 1)
    le_rfl le_rfl f (y - x)
  rw [norm_iteratedFDeriv_one] at a
  have t : 1 + ‖y - x₀‖ ≤ 2 * (1 + ‖y - x‖) := by
    have : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
      simpa using norm_add_le (y - x) (x - x₀)
    linarith [norm_nonneg (y - x)]
  have p : 0 < 1 + ‖y - x₀‖ := by positivity
  rw [Real.rpow_neg p.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos p _)]
  have t5 : (1 + ‖y - x₀‖) ^ (5 : ℝ) ≤ 2 ^ 5 * (1 + ‖y - x‖) ^ 5 := by
    rw [← mul_pow]
    exact_mod_cast pow_le_pow_left₀ p.le t 5
  calc ‖fderiv ℝ f (y - x)‖ * (1 + ‖y - x₀‖) ^ (5 : ℝ)
      ≤ ‖fderiv ℝ f (y - x)‖ * (2 ^ 5 * (1 + ‖y - x‖) ^ 5) := by gcongr
    _ = 2 ^ 5 * ((1 + ‖y - x‖) ^ 5 * ‖fderiv ℝ f (y - x)‖) := by ring
    _ ≤ 2 ^ 5 * S := by gcongr

/-- The integrand of the derivative of a shifted smear. -/
def dker (f : Test) (v : H) (x y : E4) : E4 →L[ℝ] H :=
  (-(fderiv ℝ f (y - x))).smulRight (U.trans y v)

theorem dker_continuous (f : Test) (v : H) (x : E4) : Continuous (dker U f v x) := by
  have a : Continuous fun y => fderiv ℝ f (y - x) :=
    ((f.smooth 1).continuous_fderiv (by simp)).comp (continuous_id.sub continuous_const)
  have e : dker U f v x = fun y =>
      ((ContinuousLinearMap.lsmul ℝ ℂ).flip (U.trans y v)).comp (-(fderiv ℝ f (y - x))) := by
    ext y z; simp [dker]
  rw [e]
  exact ((ContinuousLinearMap.lsmul ℝ ℂ).flip.continuous.comp (U.trans_continuous v)).clm_comp a.neg

theorem shift_integrable (f : Test) (v : H) (x : E4) :
    Integrable fun y => f (y - x) • U.trans y v :=
  ((f.integrable (μ := volume)).comp_sub_right x).smul_bdd ‖v‖
    (U.trans_continuous v).aestronglyMeasurable (Eventually.of_forall fun x => by simp)

theorem dker_bound (f : Test) (v : H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ x y : E4, ‖x - x₀‖ ≤ 1 →
    ‖dker U f v x y‖ ≤ C * (1 + ‖y - x₀‖) ^ (-5 : ℝ) * ‖v‖ := by
  obtain ⟨C, hC, b⟩ := fderiv_bound f
  refine ⟨C, hC, fun x₀ x y hx => ?_⟩
  have n : ‖dker U f v x y‖ ≤ ‖fderiv ℝ f (y - x)‖ * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [dker, ContinuousLinearMap.smulRight_apply, norm_smul, LinearIsometryEquiv.norm_map]
    rw [GoT.neg_apply, norm_neg]
    nlinarith [(fderiv ℝ f (y - x)).le_opNorm z, norm_nonneg v]
  exact n.trans (by gcongr; exact b x₀ x y hx)

omit [InnerProductSpace ℂ H] in
theorem bound_integrable (C : ℝ) (v : H) (x₀ : E4) :
    Integrable fun y : E4 => C * (1 + ‖y - x₀‖) ^ (-5 : ℝ) * ‖v‖ := by
  have a : Integrable fun y : E4 => (1 + ‖y‖) ^ (-5 : ℝ) :=
    integrable_one_add_norm (by simp; norm_num)
  exact ((a.comp_sub_right x₀).const_mul C).mul_const _

theorem hasFDerivAt_shift [CompleteSpace H] (f : Test) (v : H) (x₀ : E4) :
    HasFDerivAt (fun x => ∫ y, f (y - x) • U.trans y v) (∫ y, dker U f v x₀ y) x₀ := by
  obtain ⟨C, -, b⟩ := dker_bound U f v
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) one_pos
    (Eventually.of_forall fun x => (shift_integrable U f v x).aestronglyMeasurable)
    (shift_integrable U f v x₀) (dker_continuous U f v x₀).aestronglyMeasurable'
    (Eventually.of_forall fun y x hx => b x₀ x y (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le))
    (bound_integrable C v x₀) (Eventually.of_forall fun y x _ => ?_)
  have a : HasFDerivAt (fun x => f (y - x)) (-(fderiv ℝ f (y - x))) x := by
    have h := (f.differentiable.differentiableAt (x := y - x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_sub y)
    have e : -(fderiv ℝ f (y - x)) =
        (fderiv ℝ f (y - x)).comp (-ContinuousLinearMap.id ℝ E4) := by ext z; simp
    rw [e]
    exact h
  exact a.smul_const _

theorem dker_apply [CompleteSpace H] (f : Test) (v : H) (x e : E4) :
    (∫ y, dker U f v x y) e = ∫ y, (-∂_{e} f) (y - x) • U.trans y v := by
  obtain ⟨C, -, b⟩ := dker_bound U f v
  have i : Integrable (dker U f v x) := (bound_integrable C v x).mono'
    (dker_continuous U f v x).aestronglyMeasurable'
    (Eventually.of_forall fun y => b x x y (by simp))
  rw [ContinuousLinearMap.integral_apply i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [dker, SchwartzMap.lineDerivOp_apply_eq_fderiv, GoT.neg_apply]

theorem contDiff_shift [CompleteSpace H] (v : H) (n : ℕ) :
    ∀ f : Test, ContDiff ℝ n fun x => ∫ y, f (y - x) • U.trans y v := by
  induction n with
  | zero =>
    exact fun f => contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_shift U f v x).continuousAt)
  | succ n ih =>
    intro f
    push_cast
    refine contDiff_succ_iff_fderiv.mpr
      ⟨fun x => (hasFDerivAt_shift U f v x).differentiableAt, by simp, ?_⟩
    refine contDiff_clm_apply_iff.mpr fun e => ?_
    simp only [(hasFDerivAt_shift U f v _).fderiv, dker_apply]
    exact ih _

variable [CompleteSpace H]

theorem trans_smear_contDiff (f : Test) (v : H) : ContDiff ℝ ∞ fun x => U.trans x (smear U f v) := by
  simp only [trans_smear]
  exact contDiff_infty.mpr fun n => contDiff_shift U v n f

/-- Smeared vectors are smooth. -/
theorem smear_mem_smooth (f : Test) (v : H) : smear U f v ∈ U.smooth := trans_smear_contDiff U f v

/-- The test function with symbol `p_μ f̂`. -/
def mom (μ : Fin 4) (f : Test) : Test :=
  (if μ = 0 then -I else I) • (-∂_{EuclideanSpace.single μ (1 : ℝ)} f)

theorem symbol_mom (μ : Fin 4) (f : Test) (p : E4) : symbol (mom μ f) p = p μ * symbol f p := by
  have e (c : ℂ) (g : Test) : symbol (c • g) p = c * symbol g p := by
    have h : 𝓕 (c • g) = c • 𝓕 g := map_smul (FourierTransform.fourierCLM ℂ Test) c g
    rw [symbol_eq_fourier, symbol_eq_fourier, h, GoT.smul_apply, smul_eq_mul]
  rw [mom, e, symbol_deriv]
  split_ifs
  · linear_combination (-(p μ * symbol f p)) * I_mul_I
  · linear_combination (-(p μ * symbol f p)) * I_mul_I

/-- `P_μ` acts on smeared vectors by multiplication of the symbol with `p_μ`. -/
theorem P_smear (μ : Fin 4) (f : Test) (v : H) (w : U.smooth) (h : (w : H) = smear U f v) :
    (U.P μ w : H) = smear U (mom μ f) v := by
  have g : (U.gen (EuclideanSpace.single μ 1) w : H) =
      smear U (-∂_{EuclideanSpace.single μ (1 : ℝ)} f) v := by
    change fderiv ℝ (fun x => U.trans x (w : H)) 0 _ = _
    simp only [h, trans_smear]
    rw [(hasFDerivAt_shift U f v 0).fderiv, dker_apply]
    simp only [sub_zero, smear_apply]
  rw [mom, smear_smul, ← g]
  simp only [P]
  split_ifs <;> rfl

/-! ## Locality in the spectrum -/

omit [CompleteSpace H] in
/-- On vectors of energy at most `E` a smear only sees its symbol near the part of the spectrum
below `E`. -/
theorem smear_low_eq_zero {S : Set E4} (cS : IsClosed S) (hS : S ⊆ forwardCone)
    (sp : U.SpectrumIn S) {E : ℝ} {v : H} (hv : v ∈ U.low E) (f : Test)
    (d : Disjoint (tsupport (symbol f)) (S ∩ {p | p 0 ≤ E})) : smear U f v = 0 := by
  have c0 : Continuous fun p : E4 => p 0 := by fun_prop
  obtain ⟨b, Eb, hb⟩ : ∃ b, E < b ∧ ∀ p ∈ tsupport (symbol f), p ∈ S → b ≤ p 0 := by
    have cC : IsCompact (tsupport (symbol f) ∩ (S ∩ {p | p 0 ≤ E + 1})) :=
      (isCompact_cone_le (E + 1)).of_isClosed_subset
        ((isClosed_tsupport _).inter (cS.inter (isClosed_le c0 continuous_const)))
        fun p hp => ⟨hS hp.2.1, hp.2.2⟩
    rcases Set.eq_empty_or_nonempty (tsupport (symbol f) ∩ (S ∩ {p | p 0 ≤ E + 1})) with e | ne
    · refine ⟨E + 1, by linarith, fun p hp hpS => ?_⟩
      by_contra hlt
      exact (e ▸ (⟨hp, hpS, (not_le.mp hlt).le⟩ :
        p ∈ tsupport (symbol f) ∩ (S ∩ {p | p 0 ≤ E + 1})) : p ∈ (∅ : Set E4))
    · obtain ⟨q, hq, hm⟩ := cC.exists_isMinOn ne c0.continuousOn
      have qE : E < q 0 := by
        by_contra hle
        exact Set.disjoint_left.mp d hq.1 ⟨hq.2.1, not_lt.mp hle⟩
      refine ⟨min (E + 1) (q 0), lt_min (by linarith) qE, fun p hp hpS => ?_⟩
      by_cases h : p 0 ≤ E + 1
      · exact (min_le_right _ _).trans (hm ⟨hp, hpS, h⟩)
      · exact (min_le_left _ _).trans (not_le.mp h).le
  obtain ⟨θ, tg, -, θ0, θ1⟩ := exists_step (a := E + (b - E) / 3) (b := E + 2 * (b - E) / 3)
    (by linarith)
  let g : Test := ofSym (SchwartzMap.smulLeftCLM ℂ θ (sym f))
  have hg (p : E4) : symbol g p = θ p * symbol f p := by
    simp only [g, symbol_ofSym, SchwartzMap.smulLeftCLM_apply_apply tg, coe_sym, real_smul]
  have z1 : smear U g v = 0 := by
    refine hv g (Set.disjoint_left.mpr fun p hp hpE => ?_)
    have : tsupport (symbol g) ⊆ {p | E + (b - E) / 3 ≤ p 0} := by
      refine closure_minimal (fun q hq => ?_) (isClosed_le continuous_const c0)
      by_contra h
      exact hq (by rw [hg, θ0 q (not_le.mp h).le]; simp)
    have h1 : E + (b - E) / 3 ≤ p 0 := this hp
    have h2 : p 0 ≤ E := hpE
    linarith
  have z2 : smear U (f - g) v = 0 := by
    refine sp (f - g) (Set.disjoint_left.mpr fun p hp hpS => ?_) v
    have h1 : p ∈ tsupport (symbol f) := by
      have : Function.support (symbol (f - g)) ⊆ Function.support (symbol f) := fun q hq h0 =>
        hq (by rw [symbol_sub, hg, h0]; simp)
      exact closure_mono this hp
    have : tsupport (symbol (f - g)) ⊆ {p | p 0 ≤ E + 2 * (b - E) / 3} := by
      refine closure_minimal (fun q hq => ?_) (isClosed_le c0 continuous_const)
      by_contra h
      exact hq (by rw [symbol_sub, hg, θ1 q (not_le.mp h).le]; simp)
    have h2 : p 0 ≤ E + 2 * (b - E) / 3 := this hp
    linarith [hb p h1 hpS]
  rw [smear_sub, z1, sub_zero] at z2
  exact z2

/-- Two symbols that agree near the spectrum below `E` agree on vectors of energy at most `E`. -/
theorem smear_low_congr {S : Set E4} (cS : IsClosed S) (hS : S ⊆ forwardCone)
    (sp : U.SpectrumIn S) {E : ℝ} {v : H} (hv : v ∈ U.low E) (f g : Test)
    (h : ∀ᶠ p in 𝓝ˢ (S ∩ {p | p 0 ≤ E}), symbol f p = symbol g p) : smear U f v = smear U g v := by
  rw [← sub_eq_zero, ← smear_sub]
  refine smear_low_eq_zero U cS hS sp hv _ (Set.disjoint_left.mpr fun p hp hpK => ?_)
  refine not_mem_tsupport_iff_eventuallyEq.mpr ?_ hp
  filter_upwards [(eventually_nhdsSet_iff_forall.mp h) p hpK] with q hq
  rw [symbol_sub, hq, sub_self, Pi.zero_apply]

/-- A symbol that is one near the spectrum below `E` fixes the vectors of energy at most `E`. -/
theorem smear_low_eq_self {S : Set E4} (cS : IsClosed S) (hS : S ⊆ forwardCone)
    (sp : U.SpectrumIn S) {E : ℝ} {v : H} (hv : v ∈ U.low E) (f : Test)
    (h : ∀ᶠ p in 𝓝ˢ (S ∩ {p | p 0 ≤ E}), symbol f p = 1) : smear U f v = v := by
  refine eq_of_smear U fun g => ?_
  rw [← smear_conv]
  refine smear_low_congr U cS hS sp hv _ _ ?_
  filter_upwards [h] with p hp
  rw [symbol_conv, hp, mul_one]

theorem isClosed_forwardCone : IsClosed forwardCone := by
  have co (i : Fin 4) : Continuous fun p : E4 => p i := by fun_prop
  refine (isClosed_le continuous_const (co 0)).inter (isClosed_le ?_ ((co 0).pow 2))
  exact continuous_finset_sum _ fun k _ => (co _).pow 2

/-- An energy cutoff: symbol in `[0, 1]`, one near the cone below `E`, supported in `p⁰ < E'`. -/
theorem exists_low_cutoff {E E' : ℝ} (h : E < E') : ∃ f : Test,
    HasCompactSupport (symbol f) ∧ tsupport (symbol f) ⊆ {p | p 0 < E'} ∧
    (∀ᶠ p in 𝓝ˢ (forwardCone ∩ {p | p 0 ≤ E}), symbol f p = 1) ∧
    ∀ p, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ symbol f p = r := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (isCompact_cone_le E)
    (W := {p : E4 | p 0 < E'}) (isOpen_lt (by fun_prop) continuous_const)
    fun p hp => lt_of_le_of_lt hp.2 h
  exact ⟨ofSym χ, by rwa [symbol_ofSym], by rwa [symbol_ofSym], by rwa [symbol_ofSym],
    by rwa [symbol_ofSym]⟩

/-! ## The band `low E` -/

omit [CompleteSpace H] in
theorem isClosed_low (E : ℝ) : IsClosed (U.low E : Set H) := by
  have e : (U.low E : Set H) = ⋂ f : Test, ⋂ _ : Disjoint (tsupport (symbol f)) {p | p 0 ≤ E},
      {v | smear U f v = 0} := by
    ext v; simp only [Set.mem_iInter]; rfl
  rw [e]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (smear U f).continuous continuous_const

theorem trans_mem_low {E : ℝ} {v : H} (hv : v ∈ U.low E) (x : E4) : U.trans x v ∈ U.low E := by
  intro f hf
  change smear U f (U.trans x v) = 0
  rw [smear_trans, (mem_low U).mp hv f hf, map_zero]

theorem smear_mem_low {E : ℝ} {v : H} (hv : v ∈ U.low E) (f : Test) : smear U f v ∈ U.low E := by
  intro g hg
  change smear U g (smear U f v) = 0
  rw [smear_comm, (mem_low U).mp hv g hg, map_zero]

theorem low_le_smooth (sp : U.SpectrumIn forwardCone) (E : ℝ) : U.low E ≤ U.smooth := by
  intro v hv
  obtain ⟨f, -, -, f1, -⟩ := exists_low_cutoff (lt_add_one E)
  rw [← smear_low_eq_self U isClosed_forwardCone subset_rfl sp hv f f1]
  exact smear_mem_smooth U f v

end GoT.Band
