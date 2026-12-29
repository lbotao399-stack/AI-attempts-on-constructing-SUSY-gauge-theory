import XuGap.ActualCommonRNFieldAssembly
noncomputable section
open Filter Topology Finset
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H) (C:ℕ→H→L[ℂ]H)
  (m:ℕ) (K:ℝ) (hK:0≤K) (hC:∀ j,‖C j‖≤K*(1+(j:ℝ))^m)
  (M:ℕ→ℕ) (L:ℕ→ℝ) (hL:∀ r,0≤L r)
  (hB:∀ r j k:ℕ,(1+(k:ℝ))^r*‖R.band k*C j‖≤L r*(1+(j:ℝ))^(M r))

include hK hC hL hB in
/-- Actual assembled field inherits the literal rapid seminorm bound
with no separately hypothesized graph continuity. -/
theorem actualRNFieldAct_graphBound (r:ℕ) (v:R.smooth):
    R.pieces.p r (actualRNFieldAct R C m K hK hC M L hL hB v)≤2*L r*R.pieces.p (M r+2) v:=by
  apply R.pieces.least
  intro k
  change (1+(k:ℝ))^r*‖R.band k (actualRNFieldTotal R C v)‖≤_
  unfold actualRNFieldTotal
  rw [(R.band k).map_tsum (actualRNFieldColumn_summable R C m K hK hC v)]
  have hs:Summable (fun j=>R.band k (C j (R.band j v))):=
    (R.band k).summable (actualRNFieldColumn_summable R C m K hK hC v)
  apply le_of_tendsto (hs.hasSum.tendsto_sum_nat.norm.const_mul ((1+(k:ℝ))^r))
  refine Eventually.of_forall fun n=>?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hh:(∑ j∈range n,(1+(k:ℝ))^r*‖R.band k (C j (R.band j v))‖)≤
      ∑ j∈range n,L r*((1+(j:ℝ))^(M r)*‖R.band j v‖):=by
    apply Finset.sum_le_sum
    intro j _
    rw [←ContinuousLinearMap.mul_apply]
    refine (mul_le_mul_of_nonneg_left ((R.band k*C j).le_opNorm _) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hB r j k) (norm_nonneg _)).trans_eq (by ring)
  refine hh.trans ?_
  rw [←Finset.mul_sum]
  have he:=mul_le_mul_of_nonneg_left (R.pieces.weight_sum (M r) n v) (hL r)
  exact he.trans_eq (by ring)

def actualRNSmoothSlice (n:ℕ) (v:R.smooth):R.smooth:=⟨R.slice n v,R.slice_smooth n v⟩

omit [CompleteSpace H] in
theorem actualRNSmoothSlice_graphBound (n r:ℕ) (v:R.smooth):
    R.pieces.p r (v-actualRNSmoothSlice R n v)≤R.pieces.p (r+1) v/(1+(n:ℝ)):=by
  apply R.pieces.least
  intro k
  change (1+(k:ℝ))^r*‖R.band k ((v:H)-R.slice n v)‖≤_
  rw [map_sub,R.band_slice]
  split <;> rename_i hk
  · simp
    positivity
  · simp only [sub_zero]
    rw [le_div_iff₀ (by positivity)]
    have hnk:(n:ℝ)≤(k:ℝ):=by exact_mod_cast Nat.le_of_not_gt hk
    have hkn:(1+(n:ℝ))≤1+(k:ℝ):=by linarith
    refine (mul_le_mul_of_nonneg_left hkn (by positivity)).trans ?_
    have hp:=R.pieces.dom (r+1) k v
    rw [pow_succ] at hp
    exact (by ring : (1+(k:ℝ))^r*‖R.band k v‖*(1+(k:ℝ))=(1+(k:ℝ))^r*(1+(k:ℝ))*‖R.band k v‖).trans_le hp

#print axioms XuGap.actualRNFieldAct_graphBound
#print axioms XuGap.actualRNSmoothSlice_graphBound
end XuGap
