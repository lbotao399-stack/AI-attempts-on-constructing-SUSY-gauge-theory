import XuGap.ActualCommonGraphCyclicFull
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (X:H→L[ℂ]H)
  (hX:GraphComm S.resolution.dense (F.fields univ) X)

include hTrans in
theorem actualCommonGraph_atomCovariant (y:Momentum) (A:F.fields univ):
    ∃ B:F.fields univ,∀ v:S.resolution.smooth,
      S.translate y (A.val.act v)=B.val.act (S.translate y v):=by
  obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
  refine ⟨(a.shift y).field,?_⟩
  intro u
  rw [←ha]
  exact hTrans a.i a.f a.compact y u

include hDense hGround hTrans hX in
theorem actualCommonGraph_groundImage:
    S.cut 0 (X F.vacuum)=X F.vacuum:=
  actualSectorsComm_ground F hDense hGround
    (actualCommonGraph_atomCovariant hTrans) X hX

include hDense hGround hTrans hX in
theorem actualCommonGraph_atomColumn (q:List (ActualGroundAtom F)):
    X (actualGroundAtomColumn q F.vacuum)=actualGroundAtomColumn q (X F.vacuum):=by
  let η:=(S.input 0).includeBand (X F.vacuum)
  have hη:(η:H)=X F.vacuum:=actualCommonGraph_groundImage hDense hGround hTrans X hX
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  rw [actualGroundAtomColumn_apply,hinc,actualGroundAtomAct,actualSectorsWord_vacuum,
    actualCommonGraphWord_ground F hDense X hX η hη,actualGroundAtomColumn_apply,actualGroundAtomAct]

include hDense hGround hTrans hX in
theorem actualCommonGraph_eval (c:List (ActualGroundAtom F)→₀ℂ):
    X (actualGroundEval (F:=F) (F.vacuum:H) c)=actualGroundEval (F:=F) (X F.vacuum) c:=by
  rw [actualGroundEval,Finsupp.linearCombination_apply,actualGroundEval,Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro q _
  rw [actualCommonGraph_atomColumn hDense hGround hTrans X hX]

#print axioms XuGap.actualCommonGraph_groundImage
#print axioms XuGap.actualCommonGraph_atomColumn
#print axioms XuGap.actualCommonGraph_eval
end XuGap
