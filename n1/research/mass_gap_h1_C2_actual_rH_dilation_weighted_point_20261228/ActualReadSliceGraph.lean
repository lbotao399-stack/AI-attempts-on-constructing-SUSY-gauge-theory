import XuGap.ActualSliceFormOp
import XuGap.RealCutoff
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualSliceGraph_tail (m n:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p m ((S.resolution.input n).includeBand v-v)≤
      S.resolution.pieces.p (m+1) v/(1+(n:ℝ)):=by
  apply S.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^m*‖S.resolution.band j (S.resolution.slice n v-(v:H))‖≤_
  rw [map_sub,S.resolution.band_slice]
  by_cases hj:j<n
  · rw [if_pos hj,sub_self,norm_zero,mul_zero];positivity
  · rw [if_neg hj,zero_sub,norm_neg]
    have h:=S.resolution.pieces.dom (m+1) j v
    rw [pow_succ] at h
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h
    have hn:1+(n:ℝ)≤1+(j:ℝ):=add_le_add_left (by exact_mod_cast le_of_not_gt hj) 1
    calc
      _≤(1+(j:ℝ))^m*‖S.resolution.pieces.piece j v‖*(1+(j:ℝ)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _=_:=by ring
omit [CompleteSpace H] in
theorem actualSliceGraph_tendsto (m:ℕ) (v:S.resolution.smooth):
    Tendsto (fun n=>S.resolution.pieces.p m ((S.resolution.input n).includeBand v-v)) atTop (𝓝 0):=by
  refine squeeze_zero (g:=fun n:ℕ=>S.resolution.pieces.p (m+1) v/(1+(n:ℝ)))
    (fun _=>apply_nonneg _ _) (fun n=>actualSliceGraph_tail S m n v) ?_
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (fun n:ℕ=> show (n:ℝ)≤1+n by linarith) tendsto_natCast_atTop_atTop
variable (R:Momentum→S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ)
 {d:ℕ} {K:ℝ} (hK:0≤K)
 (hFull:∀ x u v,‖R x u v‖≤K*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
omit [CompleteSpace H] in
include hFull hK in
theorem actualRead_sliceGraph (x:Momentum) (u v:S.resolution.smooth):
    Tendsto (fun n=>R x ((S.resolution.input n).includeBand u) ((S.resolution.input n).includeBand v)) atTop (𝓝 (R x u v)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let a (n:ℕ):=(S.resolution.input n).includeBand u
  let b (n:ℕ):=(S.resolution.input n).includeBand v
  let p:=S.resolution.pieces.p d
  have ha:=actualSliceGraph_tendsto S d u
  have hb:=actualSliceGraph_tendsto S d v
  refine squeeze_zero (g:=fun n=>K*p (a n-u)*(p (b n-v)+p v)+K*p u*p (b n-v))
    (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · change ‖R x (a n) (b n)-R x u v‖≤_
    have h:(p (b n))≤p (b n-v)+p v:=(le_of_eq (congrArg p (sub_add_cancel (b n) v).symm)).trans (map_add_le_add _ _ _)
    have h1:‖R x (a n-u) (b n)‖≤K*p (a n-u)*(p (b n-v)+p v):=
      (hFull x _ _).trans (mul_le_mul_of_nonneg_left h (mul_nonneg hK (apply_nonneg _ _)))
    have h2:=hFull x u (b n-v)
    rw [map_sub,LinearMap.sub_apply] at h1
    rw [map_sub] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  · have he:Tendsto (fun n=>p (a n-u)) atTop (𝓝 0):=ha
    have hf:Tendsto (fun n=>p (b n-v)) atTop (𝓝 0):=hb
    simpa only [mul_zero,zero_mul,add_zero] using ((he.const_mul K).mul (hf.add_const (p v))).add (hf.const_mul (K*p u))
#print axioms XuGap.actualSliceGraph_tail
#print axioms XuGap.actualSliceGraph_tendsto
#print axioms XuGap.actualRead_sliceGraph
end XuGap
