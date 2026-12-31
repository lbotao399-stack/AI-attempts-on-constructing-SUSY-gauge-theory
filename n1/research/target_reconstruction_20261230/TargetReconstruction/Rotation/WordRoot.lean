import TargetReconstruction.Rotation.Rate

/-! # Squared transverse coordinates on a circle -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

lemma root_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt, ← cpow_mul_nat]
  norm_num

lemma root_real {x : ℝ} (hx : 0 ≤ x) : (x : ℂ).sqrt = ↑(Real.sqrt x) := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow, ofReal_cpow hx]
  norm_num

private lemma root_norm (z : ℂ) : ‖z.sqrt‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, root_sq]

private lemma root_lim : Tendsto Complex.sqrt (𝓝[≠] 0) (𝓝[≠] 0) := by
  have h : Tendsto Complex.sqrt (𝓝 (0 : ℂ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e (z : ℂ) : Real.sqrt ‖z‖ = ‖z.sqrt‖ :=
      (congrArg Real.sqrt (root_norm z).symm).trans (Real.sqrt_sq (norm_nonneg _))
    simpa [e] using
      (show Tendsto (fun z : ℂ => Real.sqrt ‖z‖) (𝓝 0) (𝓝 (Real.sqrt ‖(0:ℂ)‖)) from
        (by fun_prop : Continuous fun z : ℂ => Real.sqrt ‖z‖).tendsto 0)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  · filter_upwards [show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z hz
    exact fun he => hz (by rw [← root_sq z, show z.sqrt = 0 from he]; simp)

lemma cos_root_zero (a : ℂ) :
    HasDerivAt (fun z : ℂ => cos (z.sqrt * a)) (-(a^2) / 2) 0 := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp
    (((hasDerivAt_id' (0:ℂ)).mul_const (a/2)).csin)
  simp only [zero_add, zero_mul, sin_zero, sub_zero, cos_zero, one_mul, smul_eq_mul] at h
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have e : -(a^2) / 2 = -2 * (a/2)^2 := by ring
  rw [e]
  apply (((h.comp root_lim).pow 2).const_mul (-2)).congr'
  filter_upwards with z
  simp only [Function.comp_apply, smul_eq_mul, zero_add, sqrt_zero, zero_mul, cos_zero]
  rw [show z.sqrt * a = 2 * (z.sqrt * (a/2)) by ring, cos_two_mul,
    eq_sub_of_add_eq' (sin_sq_add_cos_sq _)]
  rw [mul_pow, inv_pow, root_sq]
  ring

lemma cos_root_diff (a z : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => cos (z.sqrt * a)) z := by
  by_cases hz : z = 0
  · exact hz ▸ (cos_root_zero a).differentiableAt
  by_cases hs : z ∈ slitPlane
  · exact ((differentiableAt_sqrt hs).mul_const a).ccos
  have hn : -z ∈ slitPlane := by
    simp only [mem_slitPlane_iff, not_or, not_not] at hs
    exact Or.inl (by rw [neg_re]; have : z.re ≠ 0 := fun h => hz (Complex.ext h hs.2)
                     linarith [lt_of_le_of_ne (le_of_not_gt hs.1) this])
  have e : (fun w : ℂ => cos (w.sqrt * a)) = fun w => cos ((-w).sqrt * I * a) := by
    funext w
    have h : w.sqrt ^ 2 = ((-w).sqrt * I) ^ 2 := by rw [mul_pow, root_sq, root_sq, I_sq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he <;> simp [he]
  rw [e]
  exact (((differentiableAt_sqrt hn |>.comp z (differentiableAt_id.neg)).mul_const I).mul_const a).ccos

lemma cos_bound (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (norm_add_le _ _).trans
  rw [norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (neg_le_abs _)) (Real.exp_le_exp.mpr (le_abs_self _))

lemma root_deriv : HasDerivAt (fun z : ℂ => (1-z).sqrt) (-(1:ℂ)/2) 0 := by
  have h : 1 - (0:ℂ) ∈ slitPlane := Or.inl (by simp)
  simpa [div_eq_mul_inv] using! (hasDerivAt_sqrt h).comp 0 ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
