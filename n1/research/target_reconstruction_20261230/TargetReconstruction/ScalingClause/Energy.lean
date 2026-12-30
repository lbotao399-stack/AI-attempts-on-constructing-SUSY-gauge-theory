import TargetReconstruction.ScalingClause.Defs
import TargetReconstruction.BoundaryValues.Tensor

/-! # Positive energy along the time axis

`Pair.line`: a continuous integrable function of the time whose transform vanishes at all energies `s ≥ 0` gives zero against the two-point function. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace FourierTransform
noncomputable section

/-- The integral against a bounded continuous function is a continuous functional. -/
theorem exists_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {Ψ : V → ℂ} (hΨ : Continuous Ψ) {M : ℝ} (hb : ∀ x, ‖Ψ x‖ ≤ M) :
    ∃ v : 𝓢(V, ℂ) →L[ℂ] ℂ, ∀ f, v f = ∫ x, f x * Ψ x := by
  obtain ⟨C, m, hC, h⟩ := exists_sn_clm (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure V))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hi (f : 𝓢(V, ℂ)) : Integrable fun x => f x * Ψ x :=
    f.integrable.mul_bdd (c := M) hΨ.aestronglyMeasurable (Eventually.of_forall hb)
  let A : 𝓢(V, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x * Ψ x
      map_add' := fun f g => by simp only [add_apply, add_mul]; exact integral_add (hi f) (hi g)
      map_smul' := fun c f => by simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]; exact integral_const_mul _ _ }
  refine ⟨clmOf A (M * C) m (mul_nonneg M0 hC) fun f => ?_, fun f => rfl⟩
  have e : ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure V) f‖ = ∫ x, ‖f x‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp 1 (volume : Measure V)] with x hx
    exact congrArg norm hx
  calc ‖∫ x, f x * Ψ x‖ ≤ ∫ x, ‖f x‖ * M := norm_integral_le_of_norm_le (f.integrable.norm.mul_const M)
        (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
    _ = M * ∫ x, ‖f x‖ := by rw [integral_mul_const, mul_comm]
    _ ≤ M * (C * sn m f) := mul_le_mul_of_nonneg_left (e ▸ h f) M0
    _ = _ := by ring

/-- A Schwartz function `η` with `η 0 = 1` whose transform has positive energies only. -/
theorem exists_eta : ∃ η β : 𝓢(ℝ, ℂ), η 0 = 1 ∧ (∀ v < 0, β v = 0) ∧ ∀ t : ℝ, η t = ∫ v : ℝ, β v * exp (I * ((2 * Real.pi * v * t : ℝ))) := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : HasCompactSupport fun x => ((b.normed volume x : ℝ) : ℂ) := b.hasCompactSupport_normed.comp_left ofReal_zero
  let β : 𝓢(ℝ, ℂ) := hs.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff_normed)
  have hβ (v : ℝ) : β v = (b.normed volume v : ℝ) := rfl
  have h (t : ℝ) : (𝓕⁻ β) t = ∫ v : ℝ, β v * exp (I * ((2 * Real.pi * v * t : ℝ))) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; congr 2; push_cast; ring
  refine ⟨𝓕⁻ β, β, ?_, fun v hv => ?_, h⟩
  · rw [h]
    simp only [mul_zero, ofReal_zero, exp_zero, mul_one, hβ]
    exact (integral_ofReal (𝕜 := ℂ) (f := b.normed volume)).trans (by rw [b.integral_normed]; simp)
  · have : v ∉ Function.support (b.normed (volume : Measure ℝ)) := by
      rw [b.support_normed_eq]
      simp only [Metric.mem_ball, Real.dist_eq, not_lt, b]
      rw [abs_of_neg (by linarith)]; linarith
    rw [hβ, Function.notMem_support.mp this]; simp

variable {W : Test → Test → ℂ} {C : (Fin 2 → Fin 4 → ℂ) → ℂ}

/-- `Pair.line` for a rapidly decreasing function of the time. -/
theorem Pair.line_of_decay (D : Pair W C) (f g : Test) (u : ℝ → ℂ) (hu : Continuous u) (hi : ∀ k : ℕ, Integrable fun s => ‖u s‖ * (1 + |s|) ^ k)
    (h : ∀ s : ℝ, 0 ≤ s → ∫ t : ℝ, exp (I * (s * t)) * u t = 0) : ∫ t : ℝ, u t * W f (tr (t • e) g) = 0 := by
  obtain ⟨M, hM⟩ := D.bounded f g
  have iu : Integrable u := by
    have := hi 0
    simp only [pow_zero, mul_one] at this
    exact (integrable_norm_iff hu.aestronglyMeasurable).mp this
  let Ψ : Space → ℂ := fun a => W f (tr a g)
  have cΨ : Continuous Ψ := D.continuous f g
  let Θ : Space → ℂ := fun a => ∫ t : ℝ, u t * Ψ (a + t • e)
  have cΘ : Continuous Θ := by
    refine continuous_of_dominated (bound := fun t => ‖u t‖ * M) (fun a => (by fun_prop : Continuous _).aestronglyMeasurable) (fun a => ?_)
      (iu.norm.mul_const M) (Eventually.of_forall fun t => by fun_prop)
    exact Eventually.of_forall fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have key (k : Test) : ∫ a, k a * Θ a = 0 := by
    obtain ⟨F, hF, hw⟩ := exists_superposition (μ := volume) u (fun t : ℝ => t • e) hu (by fun_prop)
      (fun k => by simpa only [norm_smul, norm_e, mul_one, Real.norm_eq_abs] using hi k) k
    have h0 : ∫ a, F a * Ψ a = 0 := by
      refine D.energy f g F fun q hq => ?_
      obtain ⟨v, hv⟩ := exists_pairing (Ψ := fun a : Space => exp (I * ⟪q, a⟫_ℝ)) (by fun_prop) (M := 1)
        (fun x => by rw [mul_comm, norm_exp_ofReal_mul_I])
      have e1 (t : ℝ) : v (tr (t • e) k) = exp (I * ((q 3 : ℝ) * t)) * v k := by
        rw [hv, hv, ← integral_const_mul, ← integral_add_right_eq_self _ (t • e)]
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        simp only [tr_apply, add_sub_cancel_right, inner_add_right, inner_smul_right]
        have : ⟪q, e⟫_ℝ = q 3 := by simp [e, EuclideanSpace.inner_single_right]
        rw [this, ofReal_add, mul_add, exp_add]; push_cast; ring_nf
      have e2 := hw v
      simp only [e1] at e2
      rw [show (fun t : ℝ => u t * (exp (I * ((q 3 : ℝ) * t)) * v k)) = fun t : ℝ => (exp (I * ((q 3 : ℝ) * t)) * u t) * v k from
        funext fun t => by ring, integral_mul_const, h _ hq, zero_mul, hv] at e2
      rw [e2]; exact integral_congr_ae (Eventually.of_forall fun a => mul_comm _ _)
    obtain ⟨v, hv⟩ := exists_pairing cΨ hM
    have e2 := hw v
    rw [hv, h0] at e2
    have e1 (t : ℝ) : v (tr (t • e) k) = ∫ a, k a * Ψ (a + t • e) := by
      rw [hv, ← integral_add_right_eq_self _ (t • e)]; simp
    have i1 : Integrable fun q : ℝ × Space => u q.1 * (k q.2 * Ψ (q.2 + q.1 • e)) := by
      simp only [← mul_assoc]
      exact (iu.mul_prod k.integrable).mul_bdd (c := M) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun q => hM _)
    calc ∫ a, k a * Θ a = ∫ a, ∫ t : ℝ, u t * (k a * Ψ (a + t • e)) := by
          refine integral_congr_ae (Eventually.of_forall fun a => ?_)
          simp only [Θ, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
      _ = ∫ t : ℝ, ∫ a, u t * (k a * Ψ (a + t • e)) := (integral_integral_swap i1).symm
      _ = 0 := by simpa only [integral_const_mul, ← e1] using e2
  have z : Θ = 0 := by
    have := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) cΘ.locallyIntegrable fun k ck sk => by
      have := key ((sk.comp_left ofReal_zero : HasCompactSupport fun x => (k x : ℂ)).toSchwartzMap (ofRealCLM.contDiff.comp ck))
      simpa [real_smul] using this
    exact (cΘ.ae_eq_iff_eq volume continuous_zero).mp this
  simpa [Θ] using congrFun z 0

/-- Positive energy along the time axis. -/
theorem Pair.line (D : Pair W C) (f g : Test) (q : ℝ → ℂ) (cq : Continuous q) (hq : Integrable q)
    (h : ∀ s : ℝ, 0 ≤ s → ∫ t : ℝ, exp (I * (s * t)) * q t = 0) : ∫ t : ℝ, q t * W f (tr (t • e) g) = 0 := by
  obtain ⟨M, hM⟩ := D.bounded f g
  obtain ⟨η, β, η0, hβ, hη⟩ := exists_eta
  have bη (k : ℕ) : ∃ B, ∀ t, (1 + |t|) ^ k * ‖η t‖ ≤ B := by
    have := fun t => pow_le_sn (m := k) le_rfl (Nat.zero_le k) η t
    exact ⟨_, fun t => by simpa using this t⟩
  have z (δ : ℝ) (δ0 : 0 < δ) : ∫ t : ℝ, q t * η (δ * t) * W f (tr (t • e) g) = 0 := by
    refine D.line_of_decay f g (fun t => q t * η (δ * t)) (cq.mul (η.continuous.comp (by fun_prop))) (fun k => ?_) fun s hs => ?_
    · obtain ⟨B, hB⟩ := bη k
      refine (hq.norm.mul_const ((1 + δ⁻¹) ^ k * B)).mono' (by have := η.continuous; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 : 1 + |t| ≤ (1 + δ⁻¹) * (1 + |δ * t|) := by
        rw [abs_mul, abs_of_pos δ0]
        have : δ⁻¹ * (δ * |t|) = |t| := by field_simp
        have h2 : 0 ≤ δ⁻¹ := by positivity
        have h3 : 0 ≤ δ * |t| := by positivity
        nlinarith
      calc ‖η (δ * t)‖ * (1 + |t|) ^ k ≤ ‖η (δ * t)‖ * ((1 + δ⁻¹) * (1 + |δ * t|)) ^ k := by gcongr
        _ = (1 + δ⁻¹) ^ k * ((1 + |δ * t|) ^ k * ‖η (δ * t)‖) := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr; exact hB _
    · have i1 : Integrable fun x : ℝ × ℝ => q x.1 * β x.2 * (exp (I * (s * x.1)) * exp (I * ((2 * Real.pi * x.2 * (δ * x.1) : ℝ)))) := by
        refine (hq.mul_prod β.integrable).mul_bdd (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [norm_mul, show I * ((s : ℂ) * x.1) = ((s * x.1 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
      calc ∫ t : ℝ, exp (I * (s * t)) * (q t * η (δ * t))
          = ∫ t : ℝ, ∫ v : ℝ, q t * β v * (exp (I * (s * t)) * exp (I * ((2 * Real.pi * v * (δ * t) : ℝ)))) := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            simp only [hη, ← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
        _ = ∫ v : ℝ, ∫ t : ℝ, q t * β v * (exp (I * (s * t)) * exp (I * ((2 * Real.pi * v * (δ * t) : ℝ)))) := integral_integral_swap i1
        _ = ∫ v : ℝ, 0 := by
            refine integral_congr_ae (Eventually.of_forall fun v => ?_)
            simp only
            rcases lt_or_ge v 0 with hv | hv
            · simp [hβ v hv]
            have := h (s + 2 * Real.pi * v * δ) (by positivity)
            calc _ = ∫ t : ℝ, β v * (exp (I * ((s + 2 * Real.pi * v * δ : ℝ) * t)) * q t) := by
                  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
                  simp only
                  rw [← exp_add, show I * ((s : ℂ) * t) + I * ((2 * Real.pi * v * (δ * t) : ℝ)) = I * ((s + 2 * Real.pi * v * δ : ℝ) * t) by push_cast; ring]
                  ring
              _ = 0 := by rw [integral_const_mul, this, mul_zero]
        _ = 0 := integral_zero _ _
  obtain ⟨B, hB⟩ := bη 0
  have cW : Continuous fun t : ℝ => W f (tr (t • e) g) := (D.continuous f g).comp (by fun_prop)
  have t1 : Tendsto (fun n : ℕ => ∫ t : ℝ, q t * η (1 / ((n : ℝ) + 1) * t) * W f (tr (t • e) g)) atTop (𝓝 (∫ t : ℝ, q t * η 0 * W f (tr (t • e) g))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖q t‖ * B * M)
      (fun n => ((cq.mul (η.continuous.comp (by fun_prop))).mul cW).aestronglyMeasurable) ((hq.norm.mul_const B).mul_const M) (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, norm_mul]
      have := hB (1 / ((n : ℝ) + 1) * t)
      rw [pow_zero, one_mul] at this
      have := (norm_nonneg _).trans this
      gcongr
      exact hM _
    · refine Tendsto.mul_const _ (Tendsto.const_mul _ ((η.continuous.tendsto 0).comp ?_))
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const t
  simp only [η0, mul_one] at t1
  refine tendsto_nhds_unique t1 ?_
  exact tendsto_const_nhds.congr fun n => (z _ (by positivity)).symm

end
end TargetReconstruction.Scaling
