import XuGap.ActualSeminormRegular
import XuGap.ActualRapidBandMap
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
theorem actualRapidBandMap_semiregular (A:ActualRapidBandMap S.resolution):
    ActualSeminormRegular S (A.linear S.resolution):=by
  intro p
  obtain ⟨C,m,hC,hbound⟩:=A.rapid p
  refine ⟨m+2,2*C,by positivity,fun x=>?_⟩
  let R:=S.resolution
  let B:=R.pieces.p (m+2) x
  have hB0:0≤B:=apply_nonneg _ _
  apply R.pieces.least
  intro j
  change (1+(j:ℝ))^p*‖R.band j (A.value R x)‖≤_
  have ht:=((R.band j).continuous.continuousAt.tendsto.comp (A.value_tendsto R x)).norm.const_mul ((1+(j:ℝ))^p)
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n => by
    change (1+(j:ℝ))^p*‖R.band j (∑ k ∈ Finset.range n, A.column k (R.band k x))‖ ≤ _
    rw [map_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _=>?_).trans ((band_series (mul_nonneg hC hB0) n).trans_eq (by change _=2*C*B;ring))
    refine (hbound j k (R.band k x)).trans ?_
    have hk : 0 < (1+(k:ℝ))^2 := by positivity
    rw [mul_one_div,le_div_iff₀ hk]
    have h:=mul_le_mul_of_nonneg_left (R.pieces.dom (m+2) k x) hC
    change C*((1+(k:ℝ))^(m+2)*‖R.band k x‖)≤C*B at h
    rw [pow_add] at h
    change _≤C*B at h
    convert h using 1;ring
#print axioms XuGap.actualRapidBandMap_semiregular
end XuGap
