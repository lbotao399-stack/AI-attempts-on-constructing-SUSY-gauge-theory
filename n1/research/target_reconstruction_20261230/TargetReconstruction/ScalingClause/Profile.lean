import TargetReconstruction.ScalingClause.Defs

/-! # A Schwartz function whose transform is `exp (-s)` for `s ≥ 0` -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap FourierTransform ComplexConjugate
noncomputable section

/-- A smooth function that vanishes far on the left and is constant far on the right, times `exp (b x)` with `b < 0`: all derivatives decay. -/
theorem decay_cut {b : ℝ} (hb : b < 0) (k n : ℕ) : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ x < -1, g x = 0) → (∃ c, ∀ x > 0, g x = c) →
    ∃ B : ℝ, ∀ x, |x| ^ k * |iteratedDeriv n (fun x => g x * Real.exp (b * x)) x| ≤ B := by
  induction n with
  | zero =>
    intro g hg h0 ⟨c, hc⟩
    let F : ℝ → ℝ := fun x => |x| ^ k * |g x * Real.exp (b * x)|
    have cF : Continuous F := by have := hg.continuous; fun_prop
    have t : Tendsto F atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop (neg_pos.mpr hb))
      have h2 := h1.const_mul (|c| * (-b)⁻¹ ^ k)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have : (-b) ≠ 0 := by linarith
      simp only [F, Function.comp_apply, id, hc x hx, abs_mul, Real.abs_exp, abs_of_pos hx, neg_mul, neg_neg]
      rw [neg_pow (b * x), mul_pow, inv_pow, neg_pow b]
      have b0 : b ^ k ≠ 0 := pow_ne_zero _ hb.ne
      have : ((-1 : ℝ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    obtain ⟨A, hA⟩ := eventually_atTop.mp (t.eventually_lt_const one_pos)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -1) (b := A)).exists_bound_of_continuousOn cF.continuousOn
    refine ⟨max 1 (max B 0), fun x => ?_⟩
    simp only [iteratedDeriv_zero]
    rcases lt_or_ge x (-1) with hx | hx
    · simp [h0 x hx]
    rcases le_total A x with h | h
    · exact (hA x h).le.trans (le_max_left _ _)
    · exact (le_abs_self _).trans ((hB x ⟨hx, h⟩).trans ((le_max_left _ _).trans (le_max_right _ _)))
  | succ n ih =>
    intro g hg h0 ⟨c, hc⟩
    have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have e : deriv (fun x => g x * Real.exp (b * x)) = fun x => (deriv g x + b * g x) * Real.exp (b * x) := by
      funext x
      have h1 := (hg.differentiable (by simp) x).hasDerivAt
      have h2 : HasDerivAt (fun x => Real.exp (b * x)) (Real.exp (b * x) * b) x := by
        simpa using ((hasDerivAt_id x).const_mul b).exp
      exact (h1.mul h2).deriv.trans (by ring)
    simp only [iteratedDeriv_succ', e]
    refine ih _ (hd.add (contDiff_const.mul hg)) (fun x hx => ?_) ⟨b * c, fun x hx => ?_⟩
    · have : g =ᶠ[𝓝 x] fun _ => 0 := eventually_of_mem (Iio_mem_nhds hx) h0
      rw [this.deriv_eq, h0 x hx]; simp
    · have : g =ᶠ[𝓝 x] fun _ => c := eventually_of_mem (Ioi_mem_nhds hx) hc
      rw [this.deriv_eq, hc x hx]; simp

/-- A real Schwartz function that is `exp (-2πx)` for `x ≥ 0`. -/
theorem exists_exp : ∃ f : 𝓢(ℝ, ℝ), ∀ x, 0 ≤ x → f x = Real.exp (-2 * Real.pi * x) := by
  let g : ℝ → ℝ := fun x => Real.smoothTransition (x + 1)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (by fun_prop)
  have g1 (x : ℝ) (hx : 0 ≤ x) : g x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨⟨fun x => g x * Real.exp (-2 * Real.pi * x), hg.mul (by fun_prop), fun k n => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨B, hB⟩ := decay_cut (b := -2 * Real.pi) (by have := Real.pi_pos; linarith) k n g hg
      (fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)) ⟨1, fun x hx => g1 x hx.le⟩
    exact ⟨B, fun x => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hB x⟩
  · show g x * _ = _
    rw [g1 x hx, one_mul]

theorem exists_profile : ∃ p : 𝓢(ℝ, ℂ), Profile p := by
  obtain ⟨f, hf⟩ := exists_exp
  let φ : 𝓢(ℝ, ℂ) := f.postcompCLM ofRealCLM
  have hφ (x : ℝ) : φ x = f x := rfl
  refine ⟨𝓕 φ, fun s hs => ?_, fun t => ?_⟩
  · have h : (𝓕⁻ (𝓕 φ)) (s / (2 * Real.pi)) = φ (s / (2 * Real.pi)) := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', hφ, hf _ (by positivity)] at h
    rw [show -2 * Real.pi * (s / (2 * Real.pi)) = -s by have := Real.pi_pos; field_simp] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]
    congr 2
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; field_simp
  · simp only [SchwartzMap.fourier_coe, Real.fourier_eq']
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, map_mul, hφ, conj_ofReal, ← exp_conj, RCLike.inner_apply, conj_trivial, conj_I]
    congr 2
    push_cast; ring

end
end TargetReconstruction.Scaling
