import Recon.Stmt.Moment

/-! # The inequality of Harnack for a function without zeros -/

noncomputable section
open scoped ENNReal ComplexConjugate Topology
open MeasureTheory Metric Set Filter

namespace Recon.Moment

theorem primitive {h : ℂ → ℂ} {R : ℝ} (dh : DifferentiableOn ℂ h (ball 0 R)) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) R, HasDerivAt F (h z) z := by
  let F (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * h (t * z)
  refine ⟨F, by simp [F], fun z hz => ?_⟩
  have z1 : ‖z‖ < R := mem_ball_zero_iff.mp hz
  obtain ⟨r, zr, rR⟩ := exists_between z1
  have r0 : 0 < r := (norm_nonneg _).trans_lt zr
  have dc : ContinuousOn (deriv h) (ball 0 R) := (dh.deriv isOpen_ball).continuousOn
  have sub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball rR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (dh.continuousOn.mono sub)
  obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (dc.mono sub)
  have B0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 (by simp [r0.le]))
  have me {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ r) : (t : ℂ) * w ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
  have ct {w : ℂ} (hw : ‖w‖ ≤ r) {k : ℂ → ℂ} (hk : ContinuousOn k (ball 0 R)) : ContinuousOn (fun t : ℝ => k (t * w)) (Icc 0 1) :=
    hk.comp (by fun_prop) fun t ht => sub (me ht hw)
  let F' (w : ℂ) (t : ℝ) : ℂ := h (t * w) + w * (deriv h (t * w) * t)
  have cF {w : ℂ} (hw : ‖w‖ ≤ r) : ContinuousOn (F' w) (Icc 0 1) :=
    (ct hw dh.continuousOn).add (continuousOn_const.mul ((ct hw dc).mul (by fun_prop)))
  have u : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have near : ball z (r - ‖z‖) ⊆ closedBall 0 r := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le w z
    linarith
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun w t => w * h ((t : ℝ) * w)) (F' := F') (x₀ := z) (bound := fun _ => B + r * B') (s := ball z (r - ‖z‖)) (ball_mem_nhds z (by linarith))
    (by
      filter_upwards [ball_mem_nhds z (by linarith : 0 < r - ‖z‖)] with w hw
      have := near hw; rw [mem_closedBall_zero_iff] at this
      exact ((continuousOn_const.mul (ct this dh.continuousOn)).mono u).aestronglyMeasurable measurableSet_uIoc)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact continuousOn_const.mul (ct zr.le dh.continuousOn)))
    (((cF zr.le).mono u).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht w hw => by
      have hw' := near hw
      have m := me (u ht) (mem_closedBall_zero_iff.mp hw')
      have t1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (u ht).1]; exact (u ht).2
      refine (norm_add_le _ _).trans (add_le_add (hB _ m) ?_)
      rw [norm_mul, norm_mul]
      calc _ ≤ r * (B' * 1) := by
            gcongr
            · exact mem_closedBall_zero_iff.mp hw'
            · exact hB' _ m
        _ = _ := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht w hw => by
      have m := sub (me (u ht) (mem_closedBall_zero_iff.mp (near hw)))
      have d1 : HasDerivAt h (deriv h (t * w)) (t * w) := (dh.differentiableAt (isOpen_ball.mem_nhds m)).hasDerivAt
      have d2 : HasDerivAt (fun w : ℂ => (t : ℂ) * w) t w := by simpa using (hasDerivAt_id w).const_mul (t : ℂ)
      have := (hasDerivAt_id w).fun_mul (d1.comp w d2)
      simpa only [F', id, one_mul, Function.comp_apply] using this)).2
  have ev : ∫ t in (0 : ℝ)..1, F' z t = h z := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun t : ℝ => (t : ℂ) * h (t * z)) (f' := F' z)
      (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have m := sub (me ht zr.le)
        have d1 : HasDerivAt h (deriv h (t * z)) (t * z) := (dh.differentiableAt (isOpen_ball.mem_nhds m)).hasDerivAt
        have d0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have d2 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by simpa using d0.mul_const z
        have := d0.fun_mul (d1.comp t d2)
        exact this.congr_deriv (by simp only [F', Function.comp_apply]; ring))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cF zr.le))
    simpa using this
  rw [ev] at key
  exact key

theorem harnack : Harnack := by
  intro g ⟨dg, bg⟩ g0 z hz
  rw [mem_closedBall_zero_iff] at hz
  have dB : DifferentiableOn ℂ g (ball 0 (2 / 3)) := dg.mono (ball_subset_ball (by norm_num))
  have nz {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 3)) : g w ≠ 0 := g0 w (ball_subset_closedBall hw)
  obtain ⟨F, F0, hF⟩ := primitive ((dB.deriv isOpen_ball).div dB fun w hw => nz hw)
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 / 3) := by simp
  have zb : z ∈ ball (0 : ℂ) (2 / 3) := by rw [mem_ball_zero_iff]; linarith
  have dv {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 3)) : HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 w := by
    have a := (dB.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.fun_mul (hF w hw).fun_neg.cexp
    refine a.congr_deriv ?_
    have := nz hw
    rw [Pi.div_apply]
    field_simp
    ring
  have cn {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 3)) : g w * Complex.exp (-F w) = g 0 := by
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (2 / 3)).isPreconnected
      (fun w hw => (dv hw).differentiableAt.differentiableWithinAt) (fun w hw => (dv hw).deriv) hw m0
    simpa [F0] using this
  set m := -Real.log ‖g 0‖ with hm
  have m0' : 0 ≤ m := by have := Real.log_nonpos (norm_nonneg _) (bg 0 (by simp)); linarith
  have lg {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 3)) : -Real.log ‖g w‖ = m - (F w).re := by
    rw [hm, ← cn hw, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.mpr (nz hw)) (Real.exp_pos _).ne', Real.log_exp]
    simp
  refine le_of_forall_pos_le_add fun s s0 => ?_
  set M := m + s / 2 with hM
  have M0 : 0 < M := by positivity
  clear_value M m
  let P (w : ℂ) : ℂ := M - F w
  have rP {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 3)) : 0 < (P w).re := by
    have a := lg hw
    have b := Real.log_nonpos (norm_nonneg _) (bg w (ball_subset_ball (by norm_num) hw))
    simp only [P, Complex.sub_re, Complex.ofReal_re]; linarith
  have ne {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 / 3)) : P w + M ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith [rP hw]
  let φ (w : ℂ) : ℂ := (P w - M) / (P w + M)
  have dP : DifferentiableOn ℂ P (ball 0 (2 / 3)) := fun w hw => ((hF w hw).differentiableAt.const_sub _).differentiableWithinAt
  have φ0 : φ 0 = 0 := by simp [φ, P, F0]
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := φ) (R₂ := 1) ((dP.sub_const _).div (dP.add_const _) fun w hw => ne hw)
    (fun w hw => by
      refine ball_subset_closedBall ?_
      rw [φ0, mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (ne hw))]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      nlinarith [rP hw, mul_pos (rP hw) M0]) zb
  rw [φ0, dist_zero_right, dist_zero_right, norm_div] at k
  have k2 : ‖P z - M‖ ≤ 1 / 2 * ‖P z + M‖ := by
    rw [← div_le_iff₀ (norm_pos_iff.mpr (ne zb))]; refine k.trans ?_; linarith
  have nM : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg M0.le]
  have a1 := norm_sub_norm_le (P z) M
  have a2 := norm_add_le (P z) M
  rw [nM] at a1 a2
  have a3 := Complex.re_le_norm (P z)
  have a4 : (P z).re = M - (F z).re := by simp [P]
  rw [lg zb]; linarith

end Recon.Moment
