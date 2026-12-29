import XuGap.ActualCommonGroundParity
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)
  (hGradeU:∀ x,Commute F.grade.sign (S.U x))
  (hOddZero:∀ l:List (ActualGroundAtom F),actualGroundWordParity l=true→actualGroundAtomCorner l=0)

include hZE hGradeU hOddZero in
theorem actualCommonCentral_grade_column (l:List (ActualGroundAtom F)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround
      (F.grade.sign (actualGroundAtomColumn l F.vacuum))=
      F.grade.sign (actualGroundUnitaryExtend Z hZ hComm hDense hGround
      (actualGroundAtomColumn l F.vacuum)):=by
  have hGrade:=actualSectorsReadComm S F.grade.sign hGradeU (energySymbol_bounded 0)
  have h0:S.cut 0 (Z F.vacuum)=Z F.vacuum:=congrArg (fun A:H→L[ℂ]H=>A F.vacuum) hZE
  let η: S.resolution.smooth:=(S.input 0).includeBand (Z F.vacuum)
  have hη:S.cut 0 (η:H)=(η:H):=by
    change S.cut 0 (S.cut 0 (Z F.vacuum))=S.cut 0 (Z F.vacuum)
    simp only [h0]
  have hEven:=actualCommonGround_even (F:=F) hDense hGround hGrade hOddZero η hη
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  have h1:F.grade.sign (actualGroundAtomColumn l F.vacuum)=
      if actualGroundWordParity l then -(actualGroundAtomColumn l F.vacuum)
      else actualGroundAtomColumn l F.vacuum:=by
    rw [actualGroundAtomColumn_apply,hinc,actualGroundAtomWord_grade l F.vacuum F.evenVacuum]
  have h2:F.grade.sign (actualGroundAtomColumn l (Z F.vacuum))=
      if actualGroundWordParity l then -(actualGroundAtomColumn l (Z F.vacuum))
      else actualGroundAtomColumn l (Z F.vacuum):=by
    rw [actualGroundAtomColumn_apply,actualGroundAtomWord_grade l η hEven]
  rw [actualGroundUnitaryExtend_column,h1,h2]
  split <;> simp only [map_neg,actualGroundUnitaryExtend_column]

include hZE hGradeU hOddZero in
theorem actualCommonCentral_grade:
    Commute (actualGroundUnitaryExtend Z hZ hComm hDense hGround) F.grade.sign:=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  have hEq:(fun v:H=>T (F.grade.sign v))=fun v:H=>F.grade.sign (T v):=by
    apply Continuous.ext_on (actualGroundEval_dense F hDense hGround)
      (T.continuous.comp F.grade.sign.continuous)
      (F.grade.sign.continuous.comp T.continuous)
    rintro _ ⟨c,rfl⟩
    change T (F.grade.sign (actualGroundEval (F:=F) (F.vacuum:H) c))=
      F.grade.sign (T (actualGroundEval (F:=F) (F.vacuum:H) c))
    rw [actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualCommonCentral_grade_column Z hZ hComm hDense hGround hZE hGradeU hOddZero l]
  apply ContinuousLinearMap.ext
  intro v
  exact congrFun hEq v

#print axioms XuGap.actualCommonCentral_grade_column
#print axioms XuGap.actualCommonCentral_grade
end XuGap
