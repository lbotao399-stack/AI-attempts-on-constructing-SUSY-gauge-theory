import XuGap.RowAssembly
import XuGap.PointForm
noncomputable section
open Set Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H) (C:ℕ→H→L[ℂ]H)
  (m:ℕ) (K:ℝ) (hK:0≤K)
  (hC:∀ j,‖C j‖≤K*(1+(j:ℝ))^m)

include hK hC in
theorem actualRNFieldColumn_summable (v:R.smooth):
    Summable (fun j=>C j (R.band j v)):=by
  apply Summable.of_norm_bounded _ (square_weight_sum.mul_left (K*R.pieces.p (m+2) v))
  intro j
  have hh:=R.pieces.dom (m+2) j v
  change (1+(j:ℝ))^(m+2)*‖R.band j v‖≤_ at hh
  calc
    _≤K*(1+(j:ℝ))^m*‖R.band j v‖:=(C j).le_of_opNorm_le (hC j) _
    _≤_:=by
      rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      have e:=mul_le_mul_of_nonneg_left hh hK
      rw [pow_add] at e
      exact (by ring : K*(1+(j:ℝ))^m*‖R.band j v‖*(1+(j:ℝ))^2=
        K*((1+(j:ℝ))^m*(1+(j:ℝ))^2*‖R.band j v‖)).trans_le e

def actualRNFieldTotal (v:R.smooth):H:=∑' j,C j (R.band j v)

variable (M:ℕ→ℕ) (L:ℕ→ℝ) (hL:∀ r,0≤L r)
  (hB:∀ r j k:ℕ,(1+(k:ℝ))^r*‖R.band k*C j‖≤L r*(1+(j:ℝ))^(M r))

include hK hC hL hB in
theorem actualRNFieldTotal_rapid (v:R.smooth):actualRNFieldTotal R C v∈R.smooth:=by
  intro r
  refine ⟨2*L r*R.pieces.p (M r+2) v,fun k=>?_⟩
  unfold actualRNFieldTotal
  rw [(R.band k).map_tsum (actualRNFieldColumn_summable R C m K hK hC v)]
  have hs:Summable (fun j=>R.band k (C j (R.band j v))):=
    (R.band k).summable (actualRNFieldColumn_summable R C m K hK hC v)
  apply le_of_tendsto (hs.hasSum.tendsto_sum_nat.norm.const_mul ((1+(k:ℝ))^r))
  refine Eventually.of_forall fun n=>?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hh:(∑ j∈Finset.range n,(1+(k:ℝ))^r*‖R.band k (C j (R.band j v))‖)≤
      ∑ j∈Finset.range n,L r*((1+(j:ℝ))^(M r)*‖R.band j v‖):=by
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

include hK hC hL hB in
/-- Assembly from literal full-output band columns: the original
weighted estimates ensure a map on the SAME rapid domain. -/
def actualRNFieldAct : R.smooth→ₗ[ℂ]R.smooth where
  toFun v:=⟨actualRNFieldTotal R C v,actualRNFieldTotal_rapid R C m K hK hC M L hL hB v⟩
  map_add' u v:=by
    apply Subtype.ext
    change actualRNFieldTotal R C (u+v)=actualRNFieldTotal R C u+actualRNFieldTotal R C v
    unfold actualRNFieldTotal
    simp only [Submodule.coe_add,map_add]
    exact (actualRNFieldColumn_summable R C m K hK hC u).tsum_add (actualRNFieldColumn_summable R C m K hK hC v)
  map_smul' c v:=by
    apply Subtype.ext
    change actualRNFieldTotal R C (c•v)=c•actualRNFieldTotal R C v
    unfold actualRNFieldTotal
    simp only [Submodule.coe_smul,map_smul]
    exact (actualRNFieldColumn_summable R C m K hK hC v).tsum_const_smul c

#print axioms XuGap.actualRNFieldColumn_summable
#print axioms XuGap.actualRNFieldTotal_rapid
#print axioms XuGap.actualRNFieldAct
end XuGap
