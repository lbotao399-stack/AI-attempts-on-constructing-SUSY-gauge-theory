import XuGap.ActualCommonGraphColumn
import XuGap.ActualCommonGroundParity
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
  (hGradeU:∀ x,Commute F.grade.sign (S.U x))

include hDense hGround hTrans hX hGradeU in
theorem actualCommonGraph_gradeColumn (l:List (ActualGroundAtom F)):
    X (F.grade.sign (actualGroundAtomColumn l F.vacuum))=
      F.grade.sign (X (actualGroundAtomColumn l F.vacuum)):=by
  have hGrade:=actualSectorsReadComm S F.grade.sign hGradeU (energySymbol_bounded 0)
  have h0:=actualCommonGraph_groundImage hDense hGround hTrans X hX
  let η: S.resolution.smooth:=(S.input 0).includeBand (X F.vacuum)
  have hη:S.cut 0 (η:H)=(η:H):=by
    change S.cut 0 (S.cut 0 (X F.vacuum))=S.cut 0 (X F.vacuum)
    simp only [h0]
  have hEven:=actualCommonGround_even (F:=F) hDense hGround hGrade
    (actualGroundCorner_exactOdd F hTrans) η hη
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  have h1:F.grade.sign (actualGroundAtomColumn l F.vacuum)=
      if actualGroundWordParity l then -(actualGroundAtomColumn l F.vacuum)
      else actualGroundAtomColumn l F.vacuum:=by
    rw [actualGroundAtomColumn_apply,hinc,actualGroundAtomWord_grade l F.vacuum F.evenVacuum]
  have h2:F.grade.sign (actualGroundAtomColumn l (X F.vacuum))=
      if actualGroundWordParity l then -(actualGroundAtomColumn l (X F.vacuum))
      else actualGroundAtomColumn l (X F.vacuum):=by
    rw [actualGroundAtomColumn_apply,actualGroundAtomWord_grade l η hEven]
  rw [actualCommonGraph_atomColumn hDense hGround hTrans X hX,h1,h2]
  split <;> simp only [map_neg,actualCommonGraph_atomColumn hDense hGround hTrans X hX]

include hDense hGround hTrans hX hGradeU in
theorem actualCommonGraph_gradeFull:Commute X F.grade.sign:=by
  have hEq:(fun v:H=>X (F.grade.sign v))=fun v:H=>F.grade.sign (X v):=by
    apply Continuous.ext_on (actualGroundEval_dense F hDense hGround)
      (X.continuous.comp F.grade.sign.continuous)
      (F.grade.sign.continuous.comp X.continuous)
    rintro _ ⟨c,rfl⟩
    change X (F.grade.sign (actualGroundEval (F:=F) (F.vacuum:H) c))=
      F.grade.sign (X (actualGroundEval (F:=F) (F.vacuum:H) c))
    rw [actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualCommonGraph_gradeColumn hDense hGround hTrans X hX hGradeU l]
  apply ContinuousLinearMap.ext
  intro v
  exact congrFun hEq v

#print axioms XuGap.actualCommonGraph_gradeColumn
#print axioms XuGap.actualCommonGraph_gradeFull
end XuGap
