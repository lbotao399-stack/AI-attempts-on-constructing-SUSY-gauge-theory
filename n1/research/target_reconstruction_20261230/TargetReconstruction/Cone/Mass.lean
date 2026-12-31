import TargetReconstruction.Cone.Nodes

namespace TargetReconstruction.Cone
open MeasureTheory Filter Metric
open scoped ContDiff Convolution
noncomputable section

/-- The spatial profile is a convolution of two smooth functions of compact support. -/
theorem wideNode : WideNode := by
  intro b φ hb hφ R hR
  let f := fun z : Fin 3 → ℝ => φ ((R : ℝ)⁻¹ • z)
  have h : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hf : HasCompactSupport f := hφ.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero h))
  have hc : Continuous f := hφ.1.continuous.comp (by fun_prop)
  let L := (ContinuousLinearMap.mul ℝ ℝ).flip
  change Bump (f ⋆[L, volume] b)
  exact ⟨hb.2.contDiff_convolution_right L hc.locallyIntegrable hb.1, hf.convolution L hb.2⟩

namespace Mass
abbrev E := Fin 3 → ℝ
def time : ContDiffBump (0 : ℝ) := ⟨1/16, 1/8, by norm_num, by norm_num⟩
def inner : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩
def outer : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩

theorem plateau {R : ℕ} (hR : 1 ≤ (R : ℝ)) {y : E} (hy : y ∈ closedBall 0 (R : ℝ)) :
    wide inner outer R y = ∫ z, inner z := by
  unfold wide
  rw [← integral_sub_left_eq_self inner volume y]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : 1 ≤ ‖y - z‖
  · rw [inner.zero_of_le_dist (by rw [dist_zero_right]; exact hz), zero_mul]
  have h : 0 < (R : ℝ) := by linarith
  rw [outer.one_of_mem_closedBall, mul_one]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    inv_mul_le_iff₀ h]
  rw [mem_closedBall_zero_iff] at hy
  change ‖z‖ ≤ (R : ℝ) * 2
  have hl := norm_sub_le y (y - z)
  rw [sub_sub_cancel] at hl
  linarith

end Mass
open Mass

/-- A growing ball on which the convolution is constant gives the cubic lower bound. -/
theorem massNode : MassNode := by
  have ht : TimeBump time := by
    refine ⟨⟨time.contDiff, time.hasCompactSupport⟩, fun s hs => ?_⟩
    rw [time.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs] at hs
    exact hs.trans_lt (by change (1:ℝ)/8 < 1/4; norm_num)
  have hb : Bump inner := ⟨inner.contDiff, inner.hasCompactSupport⟩
  have hφ : Bump outer := ⟨outer.contDiff, outer.hasCompactSupport⟩
  have hp : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have ht' := time.integral_pos (μ := volume)
  have hb' := inner.integral_pos (μ := volume)
  refine ⟨time, inner, outer, ht, hb, hφ,
    (∫ t, time t)^2 * (volume.real (ball (0 : E) 1) * (∫ z, inner z)^2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  obtain ⟨hc, hs⟩ := wideNode _ _ hb hφ R hR
  have hi : Integrable (fun y => wide inner outer R y ^ 2) volume := by
    simp only [sq]
    exact (hc.continuous.mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h := setIntegral_le_integral (s := closedBall 0 (R : ℝ)) hi
    (Eventually.of_forall fun _ => sq_nonneg _)
  rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (∫ z, inner z)^2)
      (fun y hy => congrArg (· ^ 2) (plateau (by exact_mod_cast hR) hy)),
    setIntegral_const, Measure.addHaar_real_closedBall _ _ (by positivity), smul_eq_mul,
    show Module.finrank ℝ E = 3 by simp [E]] at h
  unfold mass
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (sq_nonneg (∫ t, time t)))
  ring

end
end TargetReconstruction.Cone
