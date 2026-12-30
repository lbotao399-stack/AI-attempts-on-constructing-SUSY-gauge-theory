import SchwartzKernel.Atom
import SchwartzKernel.Integral
import SchwartzKernel.Multi

/-! # Helper for `KernelOfDecay`: a test function as an integral of plane waves in a window -/

noncomputable section
open scoped ContDiff SchwartzMap Topology FourierTransform InnerProductSpace Real
open MeasureTheory Filter Complex Module SchwartzKernel

namespace Recon.Smooth

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem integrable_inv (μ : Measure W) [μ.IsAddHaarMeasure] : Integrable (fun x : W => ((1 + ‖x‖) ^ (finrank ℝ W + 1))⁻¹) μ := by
  have := integrable_one_add_norm (E := W) (μ := μ) (r := ((finrank ℝ W + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- A continuous function that decays faster than any power has all moments. -/
theorem integrable_moment (μ : Measure W) [μ.IsAddHaarMeasure] {F : W → ℂ} (hF : Continuous F)
    (h : ∀ N : ℕ, ∃ C : ℝ, ∀ p, (1 + ‖p‖) ^ N * ‖F p‖ ≤ C) (n : ℕ) : Integrable (fun p => (1 + ‖p‖) ^ n * ‖F p‖) μ := by
  obtain ⟨C, hC⟩ := h (n + (finrank ℝ W + 1))
  refine ((integrable_inv μ).const_mul C).mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ = (1 + ‖p‖) ^ (n + (finrank ℝ W + 1)) * ‖F p‖ := by rw [pow_add]; ring
    _ ≤ C := hC p
end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem schwartz_decay (u : 𝓢(V, ℂ)) (N : ℕ) : ∃ C : ℝ, ∀ p, (1 + ‖p‖) ^ N * ‖u p‖ ≤ C :=
  ⟨2 ^ N * sn N u, fun p => by simpa using pow_le_sn le_rfl (Nat.zero_le N) u p⟩

/-- The plane waves in a window. -/
def pw (θ : 𝓢(V, ℂ)) (p : V) : 𝓢(V, ℂ) := atom θ (0, p)

omit [MeasurableSpace V] [BorelSpace V] in
theorem pw_continuous (θ : 𝓢(V, ℂ)) (hθ : HasCompactSupport θ) : Continuous (pw θ) :=
  (continuous_atom θ hθ).comp (continuous_const.prodMk continuous_id)

omit [MeasurableSpace V] [BorelSpace V] in
theorem pw_tendsto (θ : 𝓢(V, ℂ)) (hθ : HasCompactSupport θ) (m : ℕ) (p : V) :
    Tendsto (fun a => sn m (pw θ a - pw θ p)) (𝓝 p) (𝓝 0) := by
  have c : Continuous fun a => sn m (pw θ a - pw θ p) := (continuous_sn m).comp ((pw_continuous θ hθ).sub continuous_const)
  simpa using c.tendsto p

theorem pw_int (θ : 𝓢(V, ℂ)) (hθ : HasCompactSupport θ) (u : 𝓢(V, ℂ)) (m : ℕ) : Integrable fun p => ‖u p‖ * sn m (pw θ p) := by
  obtain ⟨C, h0, h⟩ := atom_bound θ m
  refine ((integrable_moment volume u.continuous (schwartz_decay u) m).const_mul C).mono'
    (u.continuous.norm.mul ((continuous_sn m).comp (pw_continuous θ hθ))).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sn_nonneg _ _))]
  have := h (0, p)
  simp only [wt, norm_zero, add_zero, one_mul] at this
  calc _ ≤ ‖u p‖ * (C * (1 + ‖p‖) ^ m) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

/-- `f` is the integral of its Fourier transform against the plane waves in a window that is 1 on the support of `f`. -/
theorem pw_rep (θ : 𝓢(V, ℂ)) (hθ : HasCompactSupport θ) (f : 𝓢(V, ℂ)) (hf : ∀ x, θ x * f x = f x) (m : ℕ) :
    Rep (sn m) (pw θ) ℂ (𝓕 (f : V → ℂ)) f := by
  set u := SchwartzMap.fourierTransformCLM ℂ f with hu
  have e : 𝓕 (f : V → ℂ) = u := rfl
  rw [e]
  refine ⟨u.continuous, pw_int θ hθ u m, fun L ⟨C, hC, hL⟩ => ?_⟩
  have key := integral_clm (μ := (volume : Measure V)) (fun p => u p • pw θ p) (u.continuous.smul (pw_continuous θ hθ)) f (fun x => ?_)
    (fun n => (pw_int θ hθ u n).congr (Eventually.of_forall fun p => (map_smul_eq_mul _ _ _).symm)) (clmOf L C m hC hL)
  · simpa only [clmOf_apply, map_smul] using key
  · have inv : 𝓕⁻ (𝓕 (f : V → ℂ)) x = f x := congrFun (f.continuous.fourier_inversion f.integrable u.integrable) x
    rw [Real.fourierIntegralInv_eq', e] at inv
    symm
    calc _ = ∫ p, θ x * (cexp (((2 * π * ⟪p, x⟫_ℝ : ℝ) : ℂ) * I) • u p) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [SchwartzMap.smul_apply, pw, atom_apply, wave, smul_eq_mul, real_inner_comm, sub_zero]; ring
      _ = _ := by rw [integral_const_mul, inv, hf]

end Recon.Smooth
