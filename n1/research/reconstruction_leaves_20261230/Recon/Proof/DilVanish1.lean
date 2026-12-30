import Recon.Stmt.DilationNodes
import Recon.Proof.KernelTurned

/-! # The flux through a small shell (tools for `Vanish`) -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit LatticeDag.Charges

namespace Recon.Flow.Van

/-- `x_ν ∂_μ` commutes with dilations. -/
theorem shell_dilate {r : ℝ} (hr : 0 < r) (μ ν : Fin 4) (f : Test) :
    Decay.xT ν (partialT μ (dilate r f)) = dilate r (Decay.xT ν (partialT μ f)) := by
  ext x
  have e : (dilate r f : E4 → ℂ) = f ∘ fun x => r⁻¹ • x := funext fun x => dilate_apply hr.ne' f x
  have d : HasFDerivAt (dilate r f : E4 → ℂ) ((fderiv ℝ f (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E4)) x := by
    rw [e]; exact (f.differentiableAt.hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul r⁻¹)
  rw [Decay.xT_apply, dilate_apply hr.ne', Decay.xT_apply, partial_apply, partial_apply, d.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul, Complex.real_smul, PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

/-- The shell does not touch the point `0`. -/
theorem shell_zero {F : Test} (h : ∀ᶠ x in 𝓝 (0 : E4), F x = 1) (μ ν : Fin 4) : (0 : E4) ∉ tsupport (Decay.xT ν (partialT μ F)) := by
  obtain ⟨O, hO, Oo, O0⟩ := eventually_nhds_iff.1 h
  exact fun k => Set.disjoint_left.1 (partial_away Oo hO) (Decay.xT_support _ _ k) O0

theorem shell_compact {F : Test} (h : HasCompactSupport F) (μ ν : Fin 4) : HasCompactSupport (Decay.xT ν (partialT μ F)) :=
  h.of_isClosed_subset (isClosed_tsupport _) ((Decay.xT_support _ _).trans (partial_support _ _))

/-- A function that is continuous on the support of `k` can be integrated against `k`. -/
theorem integrable_mul {k : Test} (hk : HasCompactSupport k) {G : E4 → ℂ} (hG : ContinuousOn G (tsupport k)) : Integrable fun y => G y * k y := by
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 ((hG.mul k.continuous.continuousOn).integrableOn_compact hk.isCompact)
  exact subset_tsupport _ (right_ne_zero_of_mul hx)

/-- A small dilated cutoff is a hole. -/
theorem hole_dilate {T : Theory} {l : Word T.L} (hl : ∀ f ∈ tests l, (0 : E4) ∉ tsupport f) {F : Test} (cF : HasCompactSupport F)
    (oF : ∀ᶠ x in 𝓝 (0 : E4), F x = 1) : ∀ᶠ r in 𝓝[>] (0 : ℝ), Hole l (dilate r F) := by
  obtain ⟨s, s0, hs⟩ := Regular.ball_free (tests l) hl
  obtain ⟨R, hR⟩ := cF.isCompact.isBounded.exists_norm_le
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (|R| + 1) < s := by
    have : Tendsto (fun r : ℝ => r * (|R| + 1)) (𝓝[>] 0) (𝓝 (0 * (|R| + 1))) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds s0)
  filter_upwards [small, self_mem_nhdsWithin] with r a (r0 : 0 < r)
  refine ⟨Decay.dilate_compact r0 cF, ?_, fun f hf => Set.disjoint_left.2 fun x hx => hs f hf x ?_⟩
  · have t : Tendsto (fun x : E4 => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
      have := (continuous_const_smul (r⁻¹) : Continuous fun x : E4 => r⁻¹ • x).tendsto 0
      rwa [smul_zero] at this
    filter_upwards [t.eventually oF] with x hx
    rw [dilate_apply r0.ne', hx]
  · have := hR _ (Decay.dilate_support r0 F hx)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0] at this
    exact (this.trans (mul_le_mul_of_nonneg_left ((le_abs_self R).trans (by linarith)) r0.le)).trans_lt a

/-- The integral of a function of the size `‖y‖^(δ-4)` against `k (y/r)` is `O(r^δ)`. -/
theorem scaled {k : Test} (hk : HasCompactSupport k) (k0 : (0 : E4) ∉ tsupport k) {C δ r : ℝ} (r0 : 0 < r) {S : E4 → ℂ}
    (hS : ∀ y : E4, y ≠ 0 → r⁻¹ • y ∈ tsupport k → ‖S y‖ ≤ C * ‖y‖ ^ (δ - 4)) :
    ‖∫ y, S y * dilate r k y‖ ≤ (C * ∫ x : E4, ‖x‖ ^ (δ - 4) * ‖k x‖) * r ^ δ := by
  have ne {x : E4} (hx : x ∈ tsupport k) : x ≠ 0 := fun e => k0 (e ▸ hx)
  have int : Integrable fun x : E4 => ‖x‖ ^ (δ - 4) * ‖k x‖ := by
    have c : ContinuousOn (fun x : E4 => ((‖x‖ ^ (δ - 4) : ℝ) : ℂ)) (tsupport k) := Complex.continuous_ofReal.comp_continuousOn
      (continuous_norm.continuousOn.rpow_const fun x hx => Or.inl (norm_ne_zero_iff.2 (ne hx)))
    refine (integrable_mul hk c).norm.congr (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have ch := Measure.integral_comp_smul (volume : Measure E4) (fun y => S y * dilate r k y) r
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at ch
  have ch' : ∫ y, S y * dilate r k y = (r ^ 4) • ∫ x, S (r • x) * k x := by
    have : ∀ x : E4, S (r • x) * dilate r k (r • x) = S (r • x) * k x := fun x => by
      rw [dilate_apply r0.ne', smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
    simp only [this] at ch
    rw [ch, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have b : ‖∫ x, S (r • x) * k x‖ ≤ ∫ x : E4, C * r ^ (δ - 4) * (‖x‖ ^ (δ - 4) * ‖k x‖) := by
    refine norm_integral_le_of_norm_le (int.const_mul _) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport k
    · have := hS (r • x) (smul_ne_zero r0.ne' (ne hx)) (by rwa [smul_smul, inv_mul_cancel₀ r0.ne', one_smul])
      rw [norm_smul, Real.norm_of_nonneg r0.le, Real.mul_rpow r0.le (norm_nonneg _)] at this
      rw [norm_mul]
      calc _ ≤ C * (r ^ (δ - 4) * ‖x‖ ^ (δ - 4)) * ‖k x‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := by ring
    · simp [image_eq_zero_of_nmem_tsupport hx]
  rw [ch', norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
  rw [integral_const_mul, show r ^ δ = r ^ 4 * r ^ (δ - 4) by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_add r0]; congr 1; push_cast; ring]
  ring

end Recon.Flow.Van
