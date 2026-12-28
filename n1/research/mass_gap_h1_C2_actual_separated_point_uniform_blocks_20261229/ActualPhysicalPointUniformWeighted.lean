import XuGap.RealCutoff
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces) {m:ℕ} {C:ℝ}
 (hC:0≤C)
 (hRead:∀ x u v,‖F.read x u v‖≤C*S.resolution.pieces.p m u*S.resolution.pieces.p m v)
include hC hRead in
theorem actualPhysicalPoint_bound_fromWeightedRead {e:ℝ} (he:0≤e) (x:Momentum):
    ‖physicalPoint F e x‖≤(C*2^(2*m))*(1+e)^(2*m):=by
  have hn:1+((⌊e⌋₊+1:ℕ):ℝ)≤2*(1+e):=by
    push_cast;linarith [Nat.floor_le he]
  have hcut (v:H):S.resolution.pieces.p m ((S.input e).includeBand v)≤(2*(1+e))^m*‖v‖:=
    ((S.input e).bound m v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let u:=physicalPoint F e x v
  by_cases hz:‖u‖=0
  · change ‖u‖≤_;rw [hz];positivity
  · have h:=hRead x ((S.input e).includeBand u) ((S.input e).includeBand v)
    rw [←physicalPoint_element] at h
    change ‖⟪u,u⟫_ℂ‖≤_ at h
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
    have h':‖u‖^2≤C*((2*(1+e))^m*‖u‖)*((2*(1+e))^m*‖v‖):=
      h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hcut _) hC) (hcut _) (by positivity) (by positivity))
    change ‖u‖≤_
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    calc
      ‖u‖*‖u‖=‖u‖^2:=by ring
      _≤_:=h'
      _=_:=by rw [show (2*m:ℕ)=m+m by omega];simp only [mul_pow,pow_add];ring
#print axioms XuGap.actualPhysicalPoint_bound_fromWeightedRead
end XuGap
