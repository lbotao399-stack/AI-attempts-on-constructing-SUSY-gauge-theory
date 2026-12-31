import ChargeLimit.SpatialBalance

/-! Normalized spatial means of a continuous Banach-valued function. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

open Metric
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {r C : ℝ} {G : Three → Y}

def mean (r : ℝ) (G : Three → Y) := ∫ x, mollifier r x • G x

omit [CompleteSpace Y] in
lemma mean_norm (hr : 0 < r) (h : ∀ x : Three, ‖x‖ ≤ r → ‖G x‖ ≤ C) :
    ‖mean r G‖ ≤ C := by
  refine (norm_integral_le_of_norm_le ((mollifier r).integrable.norm.mul_const C) ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_smul]
    by_cases hx : x ∈ tsupport (mollifier r)
    · exact mul_le_mul_of_nonneg_left (h x (mem_closedBall_zero_iff.mp (mollifier_support hr hx)))
        (norm_nonneg _)
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero,zero_mul,zero_mul]
  rw [integral_mul_const,mollifier_norm hr,one_mul]

lemma mean_diff (hr : 0 < r) (hc : Continuous G) (v : Y)
    (h : ∀ x : Three, ‖x‖ ≤ r → ‖G x - v‖ ≤ C) : dist (mean r G) v ≤ C := by
  have he : mean r G - v = mean r (fun x => G x - v) := by
    unfold mean
    simp_rw [smul_sub]
    rw [integral_sub (compact_smearing (mollifier_compact hr) hc)
      ((mollifier r).integrable.smul_const v),integral_smul_const,mollifier_mass hr,one_smul]
  rw [dist_eq_norm,he]
  exact mean_norm hr h

lemma mean_limit (hc : Continuous G) : Tendsto (fun r => mean r G) (𝓝[>] 0) (𝓝 (G 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0)
    (ball_mem_nhds _ (half_pos hε)))
  filter_upwards [eventually_scale,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr h
  refine (mean_diff hr.1 hc _ (C:=ε/2) ?_).trans_lt (half_lt_self hε)
  intro x hx
  rw [← dist_eq_norm]
  exact (mem_ball.mp (hd (mem_ball_zero_iff.mpr (hx.trans_lt h)))).le

end ChargeLimit.Heat
