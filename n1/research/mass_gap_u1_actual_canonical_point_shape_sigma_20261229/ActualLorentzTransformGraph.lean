import XuGap.ContinuumSector
import XuGap.LorentzDomain
noncomputable section
open Filter Topology
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)
omit [CompleteSpace H] in
theorem actualLorentzTransform_p_bound (a:L) {K:ℝ} (hK:0≤K)
    (h:EnergyLipschitz (A.momentum a) K) (u:S.resolution.smooth) (m:ℕ):
    S.resolution.pieces.p m (A.transform a u)≤
      (1+K)^m*(2*S.resolution.pieces.p (m+2) u):=by
  apply S.resolution.pieces.least
  intro j
  let W:=(A.motion a).W
  change (1+(j:ℝ))^m*‖S.resolution.band j (W u)‖≤_
  have ht:=(S.resolution.band j).continuous.continuousAt.tendsto.comp
    (W.continuous.continuousAt.tendsto.comp (S.resolution.exhaustive u))
  apply le_of_tendsto (ht.norm.const_mul ((1+(j:ℝ))^m))
  filter_upwards with n
  simp only [Function.comp_apply,_root_.map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity:0≤(1+(j:ℝ))^m)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _=>(A.motion a).weight hK h u m j k)).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (S.resolution.pieces.weight_sum m n u) (by positivity)
omit [CompleteSpace H] in
theorem actualLorentzTransform_p_continuity (a:L) (u:ℕ→S.resolution.smooth) (v:S.resolution.smooth)
    (h:∀ m,Tendsto (fun n=>S.resolution.pieces.p m (u n-v)) atTop (𝓝 0)) (m:ℕ):
    Tendsto (fun n=>S.resolution.pieces.p m (A.transform a (u n)-
      A.transform a v)) atTop (𝓝 0):=by
  obtain ⟨K,hK,hLip⟩:=A.bounded a
  refine squeeze_zero (g:=fun n=>(1+K)^m*(2*S.resolution.pieces.p (m+2) (u n-v)))
    (fun _=>apply_nonneg _ _) (fun n=>?_) ?_
  · have he:A.transform a (u n)-A.transform a v=A.transform a (u n-v):=by
      apply Subtype.ext
      change (A.motion a).W (u n:H)-(A.motion a).W (v:H)=(A.motion a).W ((u n:H)-(v:H))
      rw [map_sub]
    rw [he]
    exact actualLorentzTransform_p_bound A a hK hLip _ _
  · simpa only [mul_zero] using ((h (m+2)).const_mul 2).const_mul ((1+K)^m)
#print axioms XuGap.actualLorentzTransform_p_bound
#print axioms XuGap.actualLorentzTransform_p_continuity
end XuGap
