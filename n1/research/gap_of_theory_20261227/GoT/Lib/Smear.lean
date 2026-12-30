import GoT.Compat
import GoT.Core

/-!
# Smeared translations as functions of energy and momentum

`smear U f v = ∫ f(x) U(x) v` and `fn U h v`, the function `h` of the Fourier variable.
From the proof of `SymbolBound`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Smear

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

/-- The smeared translation `∫ f(x) U(x) v dx`. -/
def smear (f : Test) (v : H) : H := ∫ x, f x • U.trans x v

omit [CompleteSpace H] in
theorem trans_zero (v : H) : U.trans 0 v = v := by
  have h := U.trans_add 0 0 v
  rw [add_zero] at h
  exact ((U.trans 0).injective h).symm

omit [CompleteSpace H] in
theorem trans_neg_inner (x : E4) (v w : H) : ⟪U.trans x v, w⟫_ℂ = ⟪v, U.trans (-x) w⟫_ℂ := by
  rw [← (U.trans (-x)).inner_map_map, ← U.trans_add, neg_add_cancel, trans_zero]

omit [CompleteSpace H] in
theorem smear_integrable (f : Test) (v : H) : Integrable fun x => f x • U.trans x v :=
  f.integrable.smul_bdd ‖v‖ (U.trans_continuous v).aestronglyMeasurable
    (Eventually.of_forall fun x => by simp)

omit [CompleteSpace H] in
theorem smear_add (f g : Test) (v : H) : smear U (f + g) v = smear U f v + smear U g v := by
  simp only [smear, GoT.add_apply, add_smul]
  exact integral_add (smear_integrable U f v) (smear_integrable U g v)

omit [CompleteSpace H] in
theorem smear_smul (c : ℂ) (f : Test) (v : H) : smear U (c • f) v = c • smear U f v := by
  simp only [smear, GoT.smul_apply, smul_assoc]
  exact integral_smul c _

/-- Adjoints: `h x = conj (f (-x))`. -/
theorem smear_adjoint (f h : Test) (e : ∀ x, h x = conj (f (-x))) (v w : H) :
    ⟪smear U f v, w⟫_ℂ = ⟪v, smear U h w⟫_ℂ := by
  have l : ⟪smear U f v, w⟫_ℂ = ∫ x, conj (f x) * ⟪U.trans x v, w⟫_ℂ := by
    rw [← inner_conj_symm, smear, ← integral_inner (smear_integrable U f v), ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [inner_smul_right]
  rw [l, smear, ← integral_inner (smear_integrable U h w),
    ← integral_neg_eq_self (fun x => ⟪v, h x • U.trans x w⟫_ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [e, trans_neg_inner]

/-- Products: convolution of tests is composition of smears. -/
theorem smear_smear (f g h : Test) (e : ∀ z, h z = ∫ x, f x * g (z - x)) (v : H) :
    smear U f (smear U g v) = smear U h v := by
  have hI : Integrable (fun p : E4 × E4 => (f p.2 * g (p.1 - p.2)) • U.trans p.1 v)
      (volume.prod volume) := by
    have k : Integrable (fun p : E4 × E4 => f p.2 * g (p.1 - p.2)) (volume.prod volume) :=
      f.integrable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) g.integrable
    refine k.smul_bdd ‖v‖ ?_ (Eventually.of_forall fun p => by simp)
    exact ((U.trans_continuous v).comp continuous_fst).aestronglyMeasurable
  have s : smear U h v = ∫ z, ∫ x, (f x * g (z - x)) • U.trans z v := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [e]
    exact (integral_smul_const _ _).symm
  rw [s, integral_integral_swap hI]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have t : U.trans x (smear U g v) = ∫ y, g y • U.trans (x + y) v := by
    have := (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (smear_integrable U g v)
    refine Eq.trans this.symm (integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp [U.trans_add]
  simp only [t]
  rw [← integral_smul, ← integral_sub_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [smul_smul]

/-- If all smears vanish, the vector is zero. -/
theorem eq_zero_of_smear (v : H) (h : ∀ f : Test, smear U f v = 0) : v = 0 := by
  have c := U.trans_continuous v
  have a : ∀ᵐ x : E4, U.trans x v = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable fun g gs gc => ?_
    let g' : Test := (gc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp gs)
    rw [← h g']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (Complex.coe_smul (g x) _).symm
  have b := (c.ae_eq_iff_eq (volume : Measure E4) continuous_const).mp a
  simpa [trans_zero] using congrFun b 0

/-! ## Functions of energy and momentum -/

/-- The function `h` of the Fourier variable, applied to the generators. -/
def fn (h : Test) (v : H) : H := smear U (𝓕⁻ h) v

theorem fn_add (g h : Test) (v : H) : fn U (g + h) v = fn U g v + fn U h v := by
  rw [fn, FourierTransform.fourierInv_add, smear_add]; rfl

omit [CompleteSpace H] in
theorem fn_smul (c : ℂ) (h : Test) (v : H) : fn U (c • h) v = c • fn U h v := by
  rw [fn, FourierTransform.fourierInv_smul, smear_smul]; rfl

theorem fn_mul (g h k : Test) (e : ∀ p, k p = g p * h p) (v : H) :
    fn U g (fn U h v) = fn U k v := by
  have q : 𝓕⁻ k = SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ g) (𝓕⁻ h) := by
    have : k = SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) g h := by
      ext p; simp [e]
    simp [this, SchwartzMap.convolution]
  refine smear_smear U _ _ _ (fun z => ?_) v
  rw [q, SchwartzMap.convolution_apply]
  rfl

theorem fn_adjoint (h k : Test) (e : ∀ p, k p = conj (h p)) (v w : H) :
    ⟪fn U h v, w⟫_ℂ = ⟪v, fn U k w⟫_ℂ := by
  refine smear_adjoint U _ _ (fun x => ?_) v w
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [e, ← Complex.exp_conj, Complex.conj_ofNat]

/-- The Fourier variable of a momentum. -/
def freq (p : E4) : E4 := (WithLp.equiv 2 _).symm fun μ => (if μ = 0 then -1 else 1) * p μ / (2 * Real.pi)

theorem freq_continuous : Continuous freq := by
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun μ => (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) μ).continuous).div_const _)

theorem symbol_eq (f : Test) (p : E4) : PoincareRep.symbol f p = 𝓕 f (freq p) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', PoincareRep.symbol]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h : -2 * Real.pi * ⟪x, freq p⟫_ℝ = x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ := by
    have := Real.pi_ne_zero
    simp only [freq, PiLp.inner_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, if_true, if_false]
    simp
    field_simp
    ring
  simp only [h, smul_eq_mul]
  rw [mul_comm, mul_comm I]

/-- A smooth function that is `1 / (C' + √(C'² - t))` for `|t| ≤ b²`. -/
theorem exists_root (b c : ℝ) (b0 : 0 < b) (bc : b < c) : ∃ M : ℝ → ℝ, M.HasTemperateGrowth ∧
    ∀ t, 0 ≤ t → t ≤ b ^ 2 → 2 * c * (t * M t) - (t * M t) ^ 2 = t := by
  have h1 : b ^ 2 < c ^ 2 := by gcongr
  let χ : ContDiffBump (0 : ℝ) := ⟨b ^ 2, (b ^ 2 + c ^ 2) / 2, by positivity, by linarith⟩
  let M : ℝ → ℝ := fun t => χ t * (c + √(c ^ 2 - t))⁻¹
  have c0 : 0 < c := b0.trans bc
  have ms : ContDiff ℝ ∞ M := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge t (c ^ 2) with h | h
    · have p : 0 < c + √(c ^ 2 - t) := by positivity
      exact χ.contDiffAt.mul ((contDiffAt_const.add
        ((contDiffAt_const.sub contDiffAt_id).sqrt (by simp; linarith))).inv p.ne')
    · have z : M =ᶠ[𝓝 t] fun _ => 0 := by
        have o : ∀ᶠ s in 𝓝 t, (b ^ 2 + c ^ 2) / 2 < s := lt_mem_nhds (by linarith)
        filter_upwards [o] with s hs
        have : χ s = 0 := χ.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; exact hs.le.trans (le_abs_self s))
        simp [M, this]
      exact contDiffAt_const.congr_of_eventuallyEq z
  refine ⟨M, (χ.hasCompactSupport.mul_right).hasTemperateGrowth ms, fun t t0 tb => ?_⟩
  have o : χ t = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg t0]; exact tb)
  have q := Real.sq_sqrt (show 0 ≤ c ^ 2 - t by linarith)
  have p : 0 < c + √(c ^ 2 - t) := by positivity
  simp only [M, o, one_mul]
  generalize √(c ^ 2 - t) = r at q p
  have e : t = (c - r) * (c + r) := by linarith
  have e' : t * (c + r)⁻¹ = c - r := by rw [e]; field_simp <;> ring
  rw [e', e]; ring

omit [CompleteSpace H] in
theorem fn_symbol (f : Test) (v : H) : fn U (𝓕 f) v = smear U f v := by simp [fn]

omit [CompleteSpace H] in
/-- A function vanishes on the spectrum if it is zero off a closed set `Z` that misses `S`. -/
theorem fn_zero {S : Set E4} (hS : U.SpectrumIn S) (h : Test) (Z : Set E4) (cZ : IsClosed Z)
    (d : Disjoint Z S) (hz : ∀ p, p ∉ Z → h (freq p) = 0) (v : H) : fn U h v = 0 := by
  refine hS (𝓕⁻ h) (d.mono_left (closure_minimal (fun p hp => ?_) cZ)) v
  by_contra n
  exact hp (by rw [symbol_eq, FourierTransform.fourier_fourierInv_eq, hz p n])

end GoT.Smear
