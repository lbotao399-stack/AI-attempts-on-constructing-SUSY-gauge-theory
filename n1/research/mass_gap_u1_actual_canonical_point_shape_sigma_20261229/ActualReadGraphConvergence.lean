import XuGap.ActualReadSliceGraph
noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
 (R:S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ)
 {d:ℕ} {K:ℝ} (hK:0≤K)
 (hFull:∀ u v,‖R u v‖≤K*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
include hFull hK in
theorem actualReadGraphConvergence (u v:S.resolution.smooth) (a b:ℕ→S.resolution.smooth)
    (ha:Tendsto (fun n=>S.resolution.pieces.p d (a n-u)) atTop (𝓝 0))
    (hb:Tendsto (fun n=>S.resolution.pieces.p d (b n-v)) atTop (𝓝 0)):
    Tendsto (fun n=>R (a n) (b n)) atTop (𝓝 (R u v)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let p:=S.resolution.pieces.p d
  refine squeeze_zero (g:=fun n=>K*p (a n-u)*(p (b n-v)+p v)+K*p u*p (b n-v))
    (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · have h:(p (b n))≤p (b n-v)+p v:=(le_of_eq (congrArg p (sub_add_cancel (b n) v).symm)).trans (map_add_le_add _ _ _)
    have h1:‖R (a n-u) (b n)‖≤K*p (a n-u)*(p (b n-v)+p v):=
      (hFull _ _).trans (mul_le_mul_of_nonneg_left h (mul_nonneg hK (apply_nonneg _ _)))
    have h2:=hFull u (b n-v)
    rw [map_sub,LinearMap.sub_apply] at h1
    rw [map_sub] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  · have he:Tendsto (fun n=>p (a n-u)) atTop (𝓝 0):=ha
    have hf:Tendsto (fun n=>p (b n-v)) atTop (𝓝 0):=hb
    simpa only [mul_zero,zero_mul,add_zero] using ((he.const_mul K).mul (hf.add_const (p v))).add (hf.const_mul (K*p u))
#print axioms XuGap.actualReadGraphConvergence
end XuGap
