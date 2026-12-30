import TargetReconstruction.ScalingClause.Defs
import TargetReconstruction.WickClause.HalfPlane

/-! # Continuation to the lower half plane

`halfPlane`: a bounded function `ρ` of the time with positive energies is, reflected, the boundary value of an analytic function on the lower half
plane, and on the imaginary axis this function is the integral of `ρ` against the rescaled profile. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap FourierTransform
open Wick (lower)
noncomputable section

/-- A function of the time with the transform `exp (-iws)` for `s ≥ 0`. -/
def Q (w : ℂ) (t : ℝ) : ℂ := ((2 * Real.pi)⁻¹ : ℝ) * ((I * (w + t))⁻¹ + (1 - I * t)⁻¹)

theorem pole_ne {w : ℂ} (hw : w ∈ lower) (t : ℝ) : w + t ≠ 0 := by
  intro h
  have : (w + t).im = 0 := by rw [h]; rfl
  simp only [add_im, ofReal_im, add_zero] at this
  exact absurd this (ne_of_lt hw)

theorem one_sub_ne (t : ℝ) : (1 : ℂ) - I * t ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this

theorem norm_one_sub (t : ℝ) : ‖(1 : ℂ) - I * t‖ ^ 2 = 1 + t ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem pole_bound (U : ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : ℂ, |w.re| ≤ U → w.im ≤ -δ → ∀ t : ℝ, 1 + t ^ 2 ≤ K * ‖w + t‖ ^ 2 := by
  refine ⟨2 + (1 + 2 * U ^ 2) / δ ^ 2, by have : 0 ≤ (1 + 2 * U ^ 2) / δ ^ 2 := by positivity
                                          linarith, fun w h1 h2 t => ?_⟩
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  have h3 : w.re ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : δ ^ 2 ≤ w.im * w.im := by nlinarith
  have h5 : 1 + 2 * U ^ 2 ≤ (1 + 2 * U ^ 2) / δ ^ 2 * (w.im * w.im) := by
    calc 1 + 2 * U ^ 2 = (1 + 2 * U ^ 2) / δ ^ 2 * δ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have h6 : 0 ≤ (1 + 2 * U ^ 2) / δ ^ 2 := by positivity
  nlinarith [mul_nonneg h6 (mul_self_nonneg (w.re + t)), sq_nonneg (t + 2 * w.re), mul_self_nonneg w.im]

theorem continuous_Q {w : ℂ} (hw : w ∈ lower) : Continuous (Q w) := by
  unfold Q
  refine continuous_const.mul (Continuous.add (Continuous.inv₀ (by fun_prop) fun t => ?_) (Continuous.inv₀ (by fun_prop) one_sub_ne))
  exact mul_ne_zero I_ne_zero (pole_ne hw t)

theorem integrable_Q {w : ℂ} (hw : w ∈ lower) : Integrable (Q w) := by
  obtain ⟨K, K1, hK⟩ := pole_bound |w.re| (neg_pos.mpr hw)
  refine (integrable_inv_one_add_sq.const_mul (‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ * (‖1 + I * w‖ * K))).mono' (continuous_Q hw).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have n1 := pole_ne hw t
  have n2 := one_sub_ne t
  have e : (I * (w + t))⁻¹ + (1 - I * t)⁻¹ = (1 + I * w) * (I * (w + t) * (1 - I * t))⁻¹ := by
    have := I_ne_zero
    field_simp; ring
  have h1 := hK w le_rfl (by simp) t
  have p1 : 0 < ‖w + t‖ := norm_pos_iff.mpr n1
  have p2 : 0 < ‖(1 : ℂ) - I * t‖ := norm_pos_iff.mpr n2
  have h2 : 1 + t ^ 2 ≤ K * (‖w + t‖ * ‖(1 : ℂ) - I * t‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h3 := norm_one_sub t
    have h4 : 0 ≤ ‖w + t‖ ^ 2 * (1 + t ^ 2) := by positivity
    calc (1 + t ^ 2) ^ 2 ≤ K * ‖w + t‖ ^ 2 * (1 + t ^ 2) := by rw [pow_two]; gcongr
      _ ≤ K * (K * ‖w + t‖ ^ 2 * (1 + t ^ 2)) := le_mul_of_one_le_left (by positivity) K1
      _ = _ := by rw [← h3]; ring
  rw [Q, e, norm_mul, norm_mul, norm_inv, norm_mul, norm_mul, norm_I, one_mul, mul_assoc, mul_assoc]
  gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm _ K]
  exact h2

/-- The transform of `Q w`. -/
theorem transform_Q {w : ℂ} (hw : w ∈ lower) (s : ℝ) (hs : 0 ≤ s) : ∫ t : ℝ, exp (I * (s * t)) * Q w t = exp (-(I * w * s)) := by
  have hw' : w.im < 0 := hw
  have π0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let H : ℝ → ℂ := fun E => if E ≤ 0 then exp (1 * E) else exp (-(I * w) * E)
  have a1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have a2 : (-(I * w)).re < 0 := by simpa using hw'
  have cH : Continuous H := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (by rintro x rfl; simp)
  have eqL (φ : ℝ → ℂ) : Set.EqOn (fun E => φ E * H E) (fun E => φ E * exp (1 * E)) (Set.Iic 0) := fun E hE => by simp only [H, if_pos hE.out]
  have eqR (φ : ℝ → ℂ) : Set.EqOn (fun E => φ E * H E) (fun E => φ E * exp (-(I * w) * E)) (Set.Ioi 0) := fun E hE => by
    simp only [H, if_neg (not_le.mpr hE.out)]
  have iH : Integrable H := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_exp_mul_complex_Iic a1 0).congr_fun (fun E hE => by simpa using (eqL 1 hE).symm) measurableSet_Iic
    · exact (integrableOn_exp_mul_complex_Ioi a2 0).congr_fun (fun E hE => by simpa using (eqR 1 hE).symm) measurableSet_Ioi
  have FH (t : ℝ) : 𝓕 H t = 2 * Real.pi * Q w (2 * Real.pi * t) := by
    have b1 : (0 : ℝ) < (1 - I * (2 * Real.pi * t : ℝ) : ℂ).re := by simp
    have b2 : (-(I * (w + (2 * Real.pi * t : ℝ)))).re < 0 := by simpa using hw'
    rw [Real.fourier_eq']
    have e0 : (fun v : ℝ => exp ((-2 * Real.pi * inner ℝ v t : ℝ) * I) • H v) = fun v => exp ((-2 * Real.pi * inner ℝ v t : ℝ) * I) * H v := rfl
    have i' : Integrable fun v : ℝ => exp ((-2 * Real.pi * inner ℝ v t : ℝ) * I) * H v := by
      refine iH.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun v => by rw [norm_exp_ofReal_mul_I])
    rw [e0, ← intervalIntegral.integral_Iic_add_Ioi i'.integrableOn i'.integrableOn (b := 0),
      setIntegral_congr_fun measurableSet_Iic (eqL _), setIntegral_congr_fun measurableSet_Ioi (eqR _)]
    have e1 (E : ℝ) : exp ((-2 * Real.pi * inner ℝ E t : ℝ) * I) * exp (1 * E) = exp ((1 - I * (2 * Real.pi * t : ℝ) : ℂ) * E) := by
      rw [← exp_add]; congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    have e2 (E : ℝ) : exp ((-2 * Real.pi * inner ℝ E t : ℝ) * I) * exp (-(I * w) * E) = exp ((-(I * (w + (2 * Real.pi * t : ℝ)))) * E) := by
      rw [← exp_add]; congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    simp only [e1, e2]
    rw [integral_exp_mul_complex_Iic b1, integral_exp_mul_complex_Ioi b2, Q]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, one_div]
    push_cast; field_simp; ring
  have iF : Integrable (𝓕 H) := by
    rw [funext FH]
    exact ((integrable_Q hw).comp_mul_left' (by have := Real.pi_pos; positivity)).const_mul _
  have k := congrFun (cH.fourierInv_fourier_eq iH iF) s
  rw [Real.fourierInv_eq'] at k
  have e3 : H s = exp (-(I * w * s)) := by
    rcases hs.eq_or_lt with rfl | h
    · simp [H]
    · simp only [H, if_neg (not_le.mpr h)]; congr 1; ring
  rw [← e3, ← k]
  have := Measure.integral_comp_mul_left (fun t : ℝ => exp (I * (s * t)) * Q w t) (2 * Real.pi)
  have p := Real.pi_pos
  rw [abs_of_pos (by positivity)] at this
  have e4 : ∫ t : ℝ, exp (I * (s * t)) * Q w t = (2 * Real.pi : ℝ) • ((2 * Real.pi)⁻¹ • ∫ t : ℝ, exp (I * (s * t)) * Q w t) := by
    rw [smul_inv_smul₀ (by positivity)]
  rw [e4, ← this, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [FH, smul_eq_mul, real_smul, RCLike.inner_apply, conj_trivial]
  rw [show ((2 * Real.pi * (s * t) : ℝ) : ℂ) * I = I * (s * (2 * Real.pi * t : ℝ)) by push_cast; ring]
  push_cast; ring

/-- The rescaled and shifted profile. -/
def scaled (p : 𝓢(ℝ, ℂ)) (u σ t : ℝ) : ℂ := (σ⁻¹ : ℝ) * p (σ⁻¹ * (t + u))

variable {p : 𝓢(ℝ, ℂ)}

theorem integral_scaled (p : 𝓢(ℝ, ℂ)) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) (φ : ℝ → ℂ) :
    ∫ t, scaled p u σ t * φ t = ∫ x, p x * φ (σ * x - u) := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun t => scaled p u σ t * φ t) u
  have h2 := Measure.integral_comp_mul_left (fun t => scaled p u σ (t - u) * φ (t - u)) σ
  rw [abs_of_pos (inv_pos.mpr hσ)] at h2
  rw [← h1, ← one_smul ℝ (∫ t, _), ← mul_inv_cancel₀ hσ.ne', mul_smul, ← h2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [scaled, sub_add_cancel, real_smul]
  rw [inv_mul_cancel_left₀ hσ.ne']
  have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  push_cast; field_simp

theorem continuous_scaled (p : 𝓢(ℝ, ℂ)) (u σ : ℝ) : Continuous (scaled p u σ) := by
  have := p.continuous; unfold scaled; fun_prop

theorem integrable_scaled (p : 𝓢(ℝ, ℂ)) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) : Integrable (scaled p u σ) := by
  have h1 := (p.integrable (μ := volume)).comp_mul_left' (inv_pos.mpr hσ).ne'
  exact (h1.comp_add_right u).const_mul _

theorem Profile.scaled_transform (P : Profile p) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ t : ℝ, exp (I * (s * t)) * scaled p u σ t = exp (-(I * (u - σ * I) * s)) := by
  have h := integral_scaled p u hσ (fun t => exp (I * (s * t)))
  simp only [mul_comm (scaled p u σ _)] at h
  rw [h]
  have e (x : ℝ) : p x * exp (I * (s * (σ * x - u : ℝ))) = exp (-(I * u * s)) * (exp (I * ((s * σ : ℝ) * x)) * p x) := by
    rw [mul_comm (p x), ← mul_assoc (exp (-(I * u * s))), ← exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [integral_const_mul, P.transform _ (by positivity), ofReal_exp, ← exp_add]
  congr 1; push_cast; ring_nf; rw [I_sq]; ring

theorem Profile.integral (P : Profile p) : ∫ t, p t = 1 := by simpa using P.transform 0 le_rfl

/-- The continuation to the lower half plane. -/
theorem halfPlane (P : Profile p) (ρ : ℝ → ℂ) {M : ℝ} (hc : Continuous ρ) (hb : ∀ t, ‖ρ t‖ ≤ M)
    (hE : ∀ q : ℝ → ℂ, Continuous q → Integrable q → (∀ s : ℝ, 0 ≤ s → ∫ t : ℝ, exp (I * (s * t)) * q t = 0) → ∫ t, q t * ρ t = 0) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R lower ∧ (∀ u : ℝ, Tendsto (fun ε : ℝ => R (u - ε * I)) (𝓝[>] 0) (𝓝 (ρ (-u)))) ∧
      ∀ u σ : ℝ, 0 < σ → R (u - σ * I) = ∫ t, scaled p u σ t * ρ t := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have iρ {q : ℝ → ℂ} (hq : Integrable q) : Integrable fun t => q t * ρ t := hq.mul_bdd (c := M) hc.aestronglyMeasurable (Eventually.of_forall hb)
  have key (u σ : ℝ) (hσ : 0 < σ) : ∫ t, Q (u - σ * I) t * ρ t = ∫ t, scaled p u σ t * ρ t := by
    have hw := Wick.sub_mem_lower u hσ
    have i1 := integrable_Q hw
    have i2 := integrable_scaled p u hσ
    have := hE (fun t => Q (u - σ * I) t - scaled p u σ t) ((continuous_Q hw).sub (continuous_scaled p u σ)) (i1.sub i2) fun s hs => by
      simp only [mul_sub]
      have b {q : ℝ → ℂ} (hq : Integrable q) : Integrable fun t : ℝ => exp (I * (s * t)) * q t :=
        hq.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => by
          rw [show I * ((s : ℂ) * t) = ((s * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I])
      rw [integral_sub (b i1) (b i2), transform_Q hw s hs, P.scaled_transform u hσ s hs, sub_self]
    simp only [sub_mul] at this
    rwa [integral_sub (iρ i1) (iρ i2), sub_eq_zero] at this
  refine ⟨fun w => ∫ t, Q w t * ρ t, fun w hw => ?_, fun u => ?_, key⟩
  · have hw' : w.im < 0 := hw
    have δ0 : 0 < -w.im / 2 := by linarith
    obtain ⟨K, K1, hK⟩ := pole_bound (|w.re| + -w.im / 2) δ0
    have near (z : ℂ) (hz : z ∈ Metric.ball w (-w.im / 2)) : |z.re| ≤ |w.re| + -w.im / 2 ∧ z.im ≤ -(-w.im / 2) := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := (abs_re_le_norm (z - w)).trans hz.le
      have h2 := (abs_im_le_norm (z - w)).trans hz.le
      rw [sub_re] at h1; rw [sub_im, abs_le] at h2
      exact ⟨by have := abs_sub_abs_le_abs_sub z.re w.re; linarith, by linarith [h2.2]⟩
    have low (z : ℂ) (hz : z ∈ Metric.ball w (-w.im / 2)) : z ∈ lower := by have := (near z hz).2; show z.im < 0; linarith
    let Q' : ℂ → ℝ → ℂ := fun z t => ((2 * Real.pi)⁻¹ : ℝ) * (-I / (I * (z + t)) ^ 2) * ρ t
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun z t => Q z t * ρ t) (F' := Q') (x₀ := w)
      (bound := fun t => ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ * K * M * (1 + t ^ 2)⁻¹) (Metric.ball_mem_nhds w δ0)
      (eventually_of_mem (Metric.ball_mem_nhds w δ0) fun z hz => ((continuous_Q (low z hz)).mul hc).aestronglyMeasurable)
      (iρ (integrable_Q hw)) (by
        refine Continuous.aestronglyMeasurable ?_
        exact (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => pow_ne_zero _ (mul_ne_zero I_ne_zero (pole_ne hw t)))).mul hc)
      (Eventually.of_forall fun t z hz => ?_) (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun t z hz => ?_)
    · exact this.2.differentiableAt.differentiableWithinAt
    · obtain ⟨h1, h2⟩ := near z hz
      have h3 := hK z h1 h2 t
      have h4 : 0 < ‖z + t‖ := norm_pos_iff.mpr (pole_ne (low z hz) t)
      have h5 : ‖-I / (I * (z + t)) ^ 2‖ ≤ K * (1 + t ^ 2)⁻¹ := by
        rw [norm_div, norm_neg, norm_I, norm_pow, norm_mul, norm_I, one_mul, div_le_iff₀ (by positivity), mul_comm K, mul_assoc,
          le_inv_mul_iff₀ (by positivity), mul_one]
        exact h3
      calc ‖Q' z t‖ ≤ ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ * (K * (1 + t ^ 2)⁻¹) * M := by
            simp only [Q', norm_mul]
            gcongr
            exact hb t
        _ = _ := by ring
    · have h1 : HasDerivAt (fun z : ℂ => I * (z + t)) I z := by simpa using ((hasDerivAt_id z).add_const (t : ℂ)).const_mul I
      have h2 := h1.inv (mul_ne_zero I_ne_zero (pole_ne (low z hz) t))
      exact ((h2.add_const _).const_mul _).mul_const _
  · have h : Tendsto (fun ε : ℝ => ∫ x, p x * ρ (ε * x - u)) (𝓝[>] 0) (𝓝 (∫ x, p x * ρ (-u))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖ * M)
        (Eventually.of_forall fun ε => (by have := p.continuous; fun_prop : Continuous _).aestronglyMeasurable)
        (Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_) (p.integrable.norm.mul_const M) (Eventually.of_forall fun x => ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
      · refine Tendsto.const_mul _ ((hc.tendsto _).comp ?_)
        exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    rw [integral_mul_const, P.integral, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [key u ε hε, integral_scaled p u hε]

end
end TargetReconstruction.Scaling
