import XuGap.ActualGroundUnitaryExtensionCovariance
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZ':ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0)
  (hComm':∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l))

/-- Pairing of true word columns identifies the Hilbert adjoint
without any extra cyclicity premise on individual fibers. -/
theorem actualGroundUnitaryExtend_adjPair (l q:List (ActualGroundAtom F)):
    ⟪actualGroundUnitaryExtend Z hZ hComm hDense hGround
      (actualGroundAtomColumn l F.vacuum),actualGroundAtomColumn q F.vacuum⟫_ℂ=
    ⟪actualGroundAtomColumn l F.vacuum,
      actualGroundUnitaryExtend (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround
      (actualGroundAtomColumn q F.vacuum)⟫_ℂ:=by
  rw [actualGroundUnitaryExtend_column,actualGroundUnitaryExtend_column,
    actualGroundAtomColumn_pair,actualGroundAtomColumn_pair,
    ←ContinuousLinearMap.adjoint_inner_right,
    ←ContinuousLinearMap.mul_apply, (hComm' _).eq,ContinuousLinearMap.mul_apply]

#print axioms XuGap.actualGroundUnitaryExtend_adjPair
end XuGap
