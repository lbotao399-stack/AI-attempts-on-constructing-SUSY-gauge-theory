import XuGap.ActualGroundCornerPairing
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

def actualGroundAtomColumn (l:List (ActualGroundAtom F)):H→L[ℂ]H:=
  actualGroundWordColumn F (l.map ActualGroundAtom.field)

theorem actualGroundAtomColumn_apply (l:List (ActualGroundAtom F)) (u:H):
    actualGroundAtomColumn l u=(actualGroundAtomAct l ((S.input 0).includeBand u):H):=rfl

/-- Ground column pair is exactly the literal reversed-conjugated
word concatenated to the second word, compressed by true E. -/
theorem actualGroundAtomColumn_pair (l q:List (ActualGroundAtom F)) (u v:H):
    ⟪actualGroundAtomColumn l u,actualGroundAtomColumn q v⟫_ℂ=
      ⟪u,actualGroundAtomCorner ((l.reverse.map ActualGroundAtom.back)++q) v⟫_ℂ:=by
  rw [actualGroundAtomColumn_apply,actualGroundAtomColumn_apply,
    actualGroundAtomCorner_apply,←(S.cut_band 0).hermitian,
    actualGroundAtomAct_append,actualGroundAtomBack_reverse,Module.End.mul_apply]
  change ⟪(actualGroundAtomAct l ((S.input 0).includeBand u):H),
      (actualGroundAtomAct q ((S.input 0).includeBand v):H)⟫_ℂ=
      ⟪((S.input 0).includeBand u:H),
        (actualGroundAtomBack l (actualGroundAtomAct q ((S.input 0).includeBand v)):H)⟫_ℂ
  exact actualGroundAtom_formal l _ _

#print axioms XuGap.actualGroundAtomColumn_apply
#print axioms XuGap.actualGroundAtomColumn_pair
end XuGap
