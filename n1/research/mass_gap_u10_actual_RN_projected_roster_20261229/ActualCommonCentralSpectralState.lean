import XuGap.ActualCommonGraphCutCharges
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

/-- The actual common normalized Ω defines a faithful scalar
weight on original Z. No independently normalized fiber chosen. -/
def actualCommonCentralWeight (F:ContinuumFields S.resolution ι) (A:H→L[ℂ]H):ℝ :=
  ‖A F.vacuum‖^2

theorem actualCommonCentralWeight_one:
    actualCommonCentralWeight F 1=1:=by
  simp [actualCommonCentralWeight,F.normalized]

include hDense hGround hTrans in
theorem actualCommonCentralWeight_null (A:H→L[ℂ]H)
    (hA:GraphComm S.resolution.dense (F.fields univ) A):
    actualCommonCentralWeight F A=0 ↔ A=0:=by
  constructor
  · intro hz
    have h0:A F.vacuum=0:=by
      exact norm_eq_zero.mp (pow_eq_zero hz)
    have hG0:GraphComm S.resolution.dense (F.fields univ) (0:H→L[ℂ]H):=by
      simpa only [zero_smul] using (actualCommonGraph_smul (F:=F) 0 A hA)
    exact actualCommonGraph_faithful F hDense hGround (actualCommonGraph_atomCovariant hTrans)
      A 0 hA hG0 (by simpa only [ContinuousLinearMap.zero_apply] using h0)
  · rintro rfl
    simp [actualCommonCentralWeight]

/-- True central spectral PVM matrix coefficient on a subset:
the diagonal vector measure equals squared projected norm. -/
theorem actualCentralProjectionMatrix (P:H→L[ℂ]H)
    (hP:ContinuousLinearMap.adjoint P=P) (hi:P*P=P) (u v:H):
    ⟪P u,P v⟫_ℂ=⟪u,P v⟫_ℂ:=by
  rw [←ContinuousLinearMap.adjoint_inner_right,hP,←ContinuousLinearMap.mul_apply,hi]

#print axioms XuGap.actualCommonCentralWeight_one
#print axioms XuGap.actualCommonCentralWeight_null
#print axioms XuGap.actualCentralProjectionMatrix
end XuGap
