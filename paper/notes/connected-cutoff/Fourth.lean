import CurvatureSU2
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Identify the fourth Taylor coefficient used by the gauge flow directly
from the local inverse of the curvature map. -/
namespace Paper.ConnectedCutoff
open YM YM.CF YM.WilsonStartup Filter
open scoped Topology ContDiff
noncomputable section

private theorem inK_remainder (G : Gauge) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (0:G.Color),
      ‖inK G y - (‖y‖^2/2 + Tensor.diagonal (fourth G) y)‖ ≤ C * ‖y‖^5 := by
  obtain ⟨p,hp⟩ := (inK_diff (G := G)).analyticAt
  have e (y : G.Color) : p.partialSum 5 y = Work.G05.blockTaylor 4 (inK G) y := by
    obtain ⟨_,h⟩ := hp
    rw [Work.G05.blockTaylor, Finset.sum_apply, FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Tensor.diagonal, Tensor.coeff, smul_apply, ← h.factorial_smul]
    rw [smul_eq_mul, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  obtain ⟨C,_,hc⟩ := (hp.isBigO_sub_partialSum_pow 5).exists_pos
  refine ⟨C,?_⟩
  filter_upwards [hc.bound] with y hy
  simpa only [zero_add,e,convert_taylor,Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) 5)] using hy

theorem su2_fourth (x : SU.group.Color) :
    Tensor.diagonal (fourth SU.group) x = ‖x‖^4/8 := by
  let G := SU.group
  let w := fun t : ℝ => inK G (t • x)
  let Q := Tensor.diagonal (fourth G) x
  have hx : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 (0:G.Color)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0}ᶜ : Set ℝ)) (continuous_id'.continuousAt (x := (0:ℝ))).tendsto).smul
        (tendsto_const_nhds (x := x))
  have hw : Tendsto w (𝓝[≠] 0) (𝓝 0) := by
    simpa only [inK_low.1, w, Function.comp_def] using! (inK_diff (G := G)).continuousAt.tendsto.comp hx
  obtain ⟨C,hb⟩ := inK_remainder G
  have ht : Tendsto (fun t : ℝ => ‖t‖ * (C * ‖x‖^5)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id'.continuousAt (x := (0:ℝ))).tendsto.norm.mul_const
      (C * ‖x‖^5)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hq : Tendsto (fun t : ℝ => (‖x‖^2 / (2-w t))^2 / 2 - Q) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hx.eventually hb, hx.eventually (recover_right G),
      eventually_mem_nhdsWithin, hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2))]
      with t h1 h2 h3 h4
    have hn : t ≠ 0 := h3
    have hn' : 2-w t ≠ 0 := (sub_pos.mpr h4).ne'
    have e : ‖t • x‖^2 = w t * (2-w t) := by
      have h := curvature_sq (recover G (t • x))
      rw [h2] at h
      exact h
    have ep : ‖t • x‖^2 = t^2 * ‖x‖^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have er : t^2 * (‖x‖^2/(2-w t)) = w t := by
      rw [← mul_div_assoc,← ep,e,mul_div_cancel_right₀ _ hn']
    have ee : t^4 * ((‖x‖^2/(2-w t))^2/2-Q) =
        inK G (t • x) - (‖t • x‖^2/2 + Tensor.diagonal (fourth G) (t • x)) := by
      rw [Tensor.homogeneous,smul_eq_mul,e]
      change _ = w t - (w t * (2-w t)/2 + t^4 * Q)
      rw [mul_sub,← mul_div_assoc,show t^4 = (t^2)^2 by ring,← mul_pow,er]
      ring
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < ‖t^4‖ from norm_pos_iff.mpr (pow_ne_zero _ hn))
    rw [← norm_mul,ee]
    refine h1.trans (le_of_eq ?_)
    rw [norm_smul,mul_pow,norm_pow]
    ring
  have hl := (((tendsto_const_nhds (x := ‖x‖^2)).div
    (hw.const_sub 2) (by norm_num)).pow 2).div_const 2
  have he := tendsto_nhds_unique (hl.sub_const Q) hq
  change Q = _
  rw [← sub_eq_zero.mp he]
  ring

theorem su2_surplus (u : SU.E) : surplus u =
    SU.group.price u ^ 3 * (4 - SU.group.price u) / 8 := by
  rw [surplus,su2_fourth,show (4:ℕ)=2*2 by decide,pow_mul,curvature_sq]
  ring

end
end Paper.ConnectedCutoff
