import ChargeCalibration.FreeKernel

namespace ChargeCalibration
open GoT MeasureTheory

/-- The distribution of x-y under two separated nonnegative smearing
functions. The weights need not be normalized to one. -/
structure Separation where
  law : Measure E4
  finite : IsFiniteMeasure law
  mass : law ≠ 0
  gap : ℝ
  radius : ℝ
  hg : 0 < gap
  hr : 0 < radius
  bounds : ∀ᵐ x ∂law, gap ≤ x 0 ∧ ‖x‖ ≤ radius

theorem point_ne {x : E4} {d : ℝ} (hd : 0 < d) (hx : d ≤ x 0) : x ≠ 0 := by
  intro h
  rw [h] at hx
  exact (not_le.mpr hd) hx

theorem off_origin (p : Separation) {F : Type} [NormedAddCommGroup F] {f : E4 → F}
    (hc : ContinuousOn f {x | x ≠ 0}) : Integrable f p.law := by
  letI := p.finite
  let K := Metric.closedBall (0 : E4) p.radius ∩ {x : E4 | p.gap ≤ x 0}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).continuous)
  have ha : ∀ᵐ x ∂p.law, x ∈ K := p.bounds.mono fun x hx =>
    ⟨Metric.mem_closedBall.mpr (by simpa using hx.2), hx.1⟩
  have hf : ContinuousOn f K := hc.mono fun _ hx => point_ne p.hg hx.2
  have hh := (hf.integrableOn_compact (μ := p.law) hk).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at hh

theorem contracted_integrable (p : Separation) : Integrable contracted p.law := by
  apply off_origin
  apply continuousOn_finset_sum
  intro μ _
  refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
  exact (continuousOn_const.mul (EuclideanSpace.proj μ).continuous.continuousOn).div
    (continuous_norm.pow 8).continuousOn
    (fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

noncomputable def floorZ (p : Separation) : ℝ :=
  p.law.real Set.univ * (6 * p.gap / p.radius^8)

theorem floorZ_pos (p : Separation) : 0 < floorZ p := by
  letI := p.finite
  have hm : 0 < p.law.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr p.mass) (measure_ne_top _ _)
  exact mul_pos hm (div_pos (mul_pos (by norm_num) p.hg) (pow_pos p.hr _))

theorem smeared_floor (p : Separation) :
    floorZ p ≤ (∫ x, contracted x ∂p.law).re := by
  letI := p.finite
  have hi := contracted_integrable p
  have h : (fun _ : E4 => 6 * p.gap / p.radius^8) ≤ᵐ[p.law]
      (fun x => (contracted x).re) := by
    filter_upwards [p.bounds] with x hx
    rw [contracted_re]
    exact div_le_div₀ (by linarith [p.hg, hx.1]) (by linarith [p.hg, hx.1])
      (pow_pos (norm_pos_iff.mpr (point_ne p.hg hx.1)) _) (pow_le_pow_left₀ (norm_nonneg x) hx.2 _)
  have hv := integral_mono_ae (integrable_const _) hi.re h
  rw [integral_const, integral_re hi] at hv
  exact hv

end ChargeCalibration

#print axioms ChargeCalibration.point_ne
#print axioms ChargeCalibration.off_origin
#print axioms ChargeCalibration.contracted_integrable
#print axioms ChargeCalibration.floorZ_pos
#print axioms ChargeCalibration.smeared_floor
