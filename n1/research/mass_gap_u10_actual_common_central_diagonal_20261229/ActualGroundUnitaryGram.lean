import XuGap.ActualGroundAtomColumnPair
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

/-- Exact unitary extension seam: any true ground-unitary commuting
with literal compressed words preserves the common all-word Gram
matrix. No inverse of an unbounded operator and no positive square
root needed for this unitary case. -/
theorem actualGroundUnitary_gram (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    (l q:List (ActualGroundAtom F)) (u v:H):
    ⟪actualGroundAtomColumn l (Z u),actualGroundAtomColumn q (Z v)⟫_ℂ=
      ⟪actualGroundAtomColumn l u,actualGroundAtomColumn q v⟫_ℂ:=by
  rw [actualGroundAtomColumn_pair,actualGroundAtomColumn_pair]
  let L:List (ActualGroundAtom F):=(l.reverse.map ActualGroundAtom.back)++q
  change ⟪Z u,actualGroundAtomCorner L (Z v)⟫_ℂ=
    ⟪u,actualGroundAtomCorner L v⟫_ℂ
  rw [←ContinuousLinearMap.mul_apply,←(hComm L).eq,ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.mul_apply,hZ]
  change ⟪u,S.cut 0 (actualGroundAtomCorner L v)⟫_ℂ=_
  exact congrArg (fun w:H=>⟪u,w⟫_ℂ)
    (actualGroundWordCorner_left F (L.map ActualGroundAtom.field) v)

#print axioms XuGap.actualGroundUnitary_gram
end XuGap
