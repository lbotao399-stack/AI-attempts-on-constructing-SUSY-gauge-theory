import XuGap.ActualDilatedSmoothTail
noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S T:JointSpectrum H) (r:ℝ) (hr:0<r)
 (hCut:∀ e:ℝ,T.cut e=S.cut (e/r))
include hCut hr in
theorem actualScaledBand_weight_bound (v:S.resolution.smooth) (m j:ℕ):
    (1+(j:ℝ))^m*‖T.resolution.band j v‖≤2*(1+r)^m*S.resolution.pieces.p (2+m) v:=by
  let C:=2*(1+r)^m*S.resolution.pieces.p (2+m) v
  change _≤C
  let n:=⌊(j:ℝ)/r⌋₊
  have hn:(n:ℝ)≤(j:ℝ)/r:=Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hr.le)
  have hlt:(j:ℝ)/r<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have hjr:(j:ℝ)<r*(1+(n:ℝ)):=by rwa [div_lt_iff₀ hr,mul_comm,add_comm] at hlt
  have hpow:(1+(j:ℝ))^m≤(1+r)^m*(1+(n:ℝ))^m:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hcontract (u:H):‖T.resolution.band j u‖≤‖u‖:=by
    simpa only [one_mul] using (T.resolution.band j).le_of_opNorm_le (T.resolution.contract j) u
  by_cases h0:n=0
  · have h:=S.resolution.norm_bound v
    refine (mul_le_mul hpow ((hcontract _).trans h) (norm_nonneg _) (by positivity)).trans ?_
    rw [h0,Nat.cast_zero,add_zero,one_pow,mul_one]
    have hp:=S.resolution.pieces.mono (show 2≤2+m by omega) v
    unfold C
    calc
      _=2*(1+r)^m*S.resolution.pieces.p 2 v:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hp (by positivity)
  · have hj:0<j:=by
      by_contra! hj
      have he:j=0:=by omega
      subst j
      simp [n] at h0
    have hzero:=actualBand_cut_zero T hj (e:=r*n) (show r*(n:ℝ)≤j by
      have h:= (le_div_iff₀ hr).mp hn
      simpa only [mul_comm] using h)
    rw [hCut,show r*(n:ℝ)/r=n by field_simp] at hzero
    have hz:T.resolution.band j (S.cut n v)=0:=by
      have h:=congrArg (fun A:H→L[ℂ]H=>A v) hzero
      simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply] using h
    have hh:‖T.resolution.band j v‖≤2*S.resolution.pieces.p (2+m) v/(1+(n:ℝ))^m:=by
      have he:T.resolution.band j (v:H)=T.resolution.band j ((v:H)-S.cut n v):=by rw [map_sub,hz,sub_zero]
      rw [he]
      exact (hcontract _).trans (actualCutTail_power S m n (Nat.pos_of_ne_zero h0) v)
    refine (mul_le_mul hpow hh (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold C
    field_simp
    ring
include hCut hr in
theorem actualSmooth_scaledCut (v:S.resolution.smooth):(v:H)∈T.resolution.smooth:=by
  intro m
  exact ⟨2*(1+r)^m*S.resolution.pieces.p (2+m) v,actualScaledBand_weight_bound S T r hr hCut v m⟩
include hCut hr in
theorem actualSmooth_scaledCut_p_le (v:S.resolution.smooth) (m:ℕ):
    T.resolution.pieces.p m ⟨v,actualSmooth_scaledCut S T r hr hCut v⟩≤2*(1+r)^m*S.resolution.pieces.p (2+m) v:=
  T.resolution.pieces.least (actualScaledBand_weight_bound S T r hr hCut v m)
include hCut hr in
theorem actualSmooth_scaledCut_iff (v:H):
    v∈T.resolution.smooth↔v∈S.resolution.smooth:=by
  constructor
  · intro hv
    apply actualSmooth_scaledCut T S r⁻¹ (inv_pos.mpr hr) _ ⟨v,hv⟩
    intro e
    rw [hCut,div_inv_eq_mul,show e*r/r=e by field_simp]
  · intro hv
    exact actualSmooth_scaledCut S T r hr hCut ⟨v,hv⟩
#print axioms XuGap.actualScaledBand_weight_bound
#print axioms XuGap.actualSmooth_scaledCut_p_le
#print axioms XuGap.actualSmooth_scaledCut
#print axioms XuGap.actualSmooth_scaledCut_iff
end XuGap
