import XuGap.ActualCommonRNCoreFieldAssembly
import XuGap.Superalgebra
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H) (C:ℕ→H→L[ℂ]H)
  (m:ℕ) (K:ℝ) (hK:0≤K) (hC:∀ j,‖C j‖≤K*(1+(j:ℝ))^m)
  (hDiag:∀ j k:ℕ, R.band k * C j = if j=k then C j else 0)

include hK hC hDiag in
/-- Original spectral-commuting charge columns have diagonal band support;
the actual assembled field total preserves each literal band action. -/
theorem actualRNDiagonalCharge_band (v:R.smooth) (k:ℕ):
    R.band k (actualRNFieldTotal R C v)=C k (R.band k v):=by
  unfold actualRNFieldTotal
  rw [(R.band k).map_tsum (actualRNFieldColumn_summable R C m K hK hC v)]
  have h (j:ℕ):R.band k (C j (R.band j v))=if j=k then C k (R.band k v) else 0:=by
    rw [←ContinuousLinearMap.mul_apply,hDiag]
    split <;> rename_i hj
    · subst j; simp
    · simp
  simp_rw [h]
  simp

omit [CompleteSpace H] in
include hK hC hDiag in
/-- For diagonal charge columns weighted output estimates follow from the
same original charge norm bound alone. No independent extra graph bound. -/
theorem actualRNDiagonalCharge_weight (r j k:ℕ):
    (1+(k:ℝ))^r*‖R.band k*C j‖≤K*(1+(j:ℝ))^(m+r):=by
  rw [hDiag]
  split <;> rename_i hj
  · subst k
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left (hC j) (by positivity)).trans_eq (by ring)
  · simp
    positivity

include hK hC hDiag in
def actualRNDiagonalCharge : Module.End ℂ R.smooth:=
  actualRNFieldAct R C m K hK hC (m+·) (fun _=>K) (fun _=>hK) (actualRNDiagonalCharge_weight R C m K hK hC hDiag)

include hK hC hDiag in
theorem actualRNDiagonalCharge_apply_band (v:R.smooth) (k:ℕ):
    R.band k (actualRNDiagonalCharge R C m K hK hC hDiag v)=C k (R.band k v):=
  actualRNDiagonalCharge_band R C m K hK hC hDiag v k

#print axioms XuGap.actualRNDiagonalCharge_band
#print axioms XuGap.actualRNDiagonalCharge_weight
#print axioms XuGap.actualRNDiagonalCharge
#print axioms XuGap.actualRNDiagonalCharge_apply_band
end XuGap
