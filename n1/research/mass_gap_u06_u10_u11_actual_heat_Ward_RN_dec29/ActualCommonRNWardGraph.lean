import XuGap.ActualCommonRNFieldRegister
import XuGap.ActualCommonRNChargeRoster
import XuGap.ActualCommonRNLocalityClosure
import XuGap.TwistedJacobi
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R:UnitResolution H}

def ActualRNGraphBound (A:Module.End ℂ R.smooth):Prop:=∀ r:ℕ,∃ s:ℕ,∃ K:ℝ,0≤K∧∀ v,R.pieces.p r (A v)≤K*R.pieces.p s v

omit [CompleteSpace H] in
theorem actualRNSeminorm_mono (r s:ℕ) (h:r≤s) (v:R.smooth):R.pieces.p r v≤R.pieces.p s v:=by
  apply R.pieces.least
  intro k
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg k)) h) (norm_nonneg _)).trans (R.pieces.dom s k v)

variable {A B:Module.End ℂ R.smooth}
omit [CompleteSpace H] in
theorem ActualRNGraphBound.comp (hA:ActualRNGraphBound A) (hB:ActualRNGraphBound B):ActualRNGraphBound (A*B):=by
  intro r
  obtain ⟨s,C,hC,h1⟩:=hA r
  obtain ⟨t,D,hD,h2⟩:=hB s
  refine ⟨t,C*D,mul_nonneg hC hD,fun v=>?_⟩
  exact ((h1 (B v)).trans (mul_le_mul_of_nonneg_left (h2 v) hC)).trans_eq (by ring)

omit [CompleteSpace H] in
theorem ActualRNGraphBound.sub (hA:ActualRNGraphBound A) (hB:ActualRNGraphBound B):ActualRNGraphBound (A-B):=by
  intro r
  obtain ⟨s,C,hC,h1⟩:=hA r
  obtain ⟨t,D,hD,h2⟩:=hB r
  refine ⟨max s t,C+D,add_nonneg hC hD,fun v=>?_⟩
  change R.pieces.p r (A v-B v)≤_
  refine (map_sub_le_add _ _ _).trans ?_
  exact (add_le_add ((h1 v).trans (mul_le_mul_of_nonneg_left (actualRNSeminorm_mono s (max s t) (Nat.le_max_left _ _) v) hC))
    ((h2 v).trans (mul_le_mul_of_nonneg_left (actualRNSeminorm_mono t (max s t) (Nat.le_max_right _ _) v) hD))).trans_eq (by ring)

omit [CompleteSpace H] in
theorem ActualRNGraphBound.add (hA:ActualRNGraphBound A) (hB:ActualRNGraphBound B):ActualRNGraphBound (A+B):=by
  intro r
  obtain ⟨s,C,hC,h1⟩:=hA r
  obtain ⟨t,D,hD,h2⟩:=hB r
  refine ⟨max s t,C+D,add_nonneg hC hD,fun v=>?_⟩
  change R.pieces.p r (A v+B v)≤_
  refine (map_add_le_add _ _ _).trans ?_
  exact (add_le_add ((h1 v).trans (mul_le_mul_of_nonneg_left (actualRNSeminorm_mono s (max s t) (Nat.le_max_left _ _) v) hC))
    ((h2 v).trans (mul_le_mul_of_nonneg_left (actualRNSeminorm_mono t (max s t) (Nat.le_max_right _ _) v) hD))).trans_eq (by ring)

theorem ActualRNFullFieldRegister.graphBound (A:ActualRNFullFieldRegister R):ActualRNGraphBound A.act:=
  fun r=>⟨A.M r+2,2*A.L r,mul_nonneg (by norm_num) (A.Lnonneg r),A.bound r⟩

theorem ActualRNDiagonalRegister.graphBound (Q:ActualRNDiagonalRegister R):ActualRNGraphBound Q.act:=by
  intro r
  refine ⟨Q.m+r+2,2*Q.K,mul_nonneg (by norm_num) Q.nonneg,?_⟩
  exact actualRNFieldAct_graphBound R Q.col Q.m Q.K Q.nonneg Q.bound (Q.m+·) (fun _=>Q.K) (fun _=>Q.nonneg)
    (actualRNDiagonalCharge_weight R Q.col Q.m Q.K Q.nonneg Q.bound Q.diagonal) r

/-- Exact original finite-band Operators(8) graded Ward remains the
full same-domain Ward for reconstructed charge and field, no separate
assumed selected global Ward relation. -/
theorem actualRNWardGraph_fromBands (Q:ActualRNDiagonalRegister R) (A B:ActualRNFullFieldRegister R) (b:Bool)
    (h:∀ (k:ℕ) (v:H),gradedDiff Q.act A.act b ⟨R.band k v,R.band_smooth k v⟩=B.act ⟨R.band k v,R.band_smooth k v⟩):
    gradedDiff Q.act A.act b=B.act:=by
  have hG:ActualRNGraphBound (gradedDiff Q.act A.act b-B.act):=by
    apply ActualRNGraphBound.sub _ B.graphBound
    cases b
    · exact (Q.graphBound.comp A.graphBound).sub (A.graphBound.comp Q.graphBound)
    · exact (Q.graphBound.comp A.graphBound).add (A.graphBound.comp Q.graphBound)
  obtain ⟨s,K,hK,hBound⟩:=hG 2
  apply sub_eq_zero.mp
  exact actualRNGraphLaw_zero R _ s K hK hBound (fun k v=>by simp only [LinearMap.sub_apply,h k v,sub_self])

#print axioms XuGap.ActualRNGraphBound.comp
#print axioms XuGap.ActualRNGraphBound.sub
#print axioms XuGap.ActualRNGraphBound.add
#print axioms XuGap.ActualRNFullFieldRegister.graphBound
#print axioms XuGap.ActualRNDiagonalRegister.graphBound
#print axioms XuGap.actualRNWardGraph_fromBands
end XuGap
