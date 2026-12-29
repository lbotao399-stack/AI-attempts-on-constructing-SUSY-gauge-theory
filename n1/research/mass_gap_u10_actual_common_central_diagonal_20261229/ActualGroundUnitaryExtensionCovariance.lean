import XuGap.ActualGroundUnitaryExtensionMove
import XuGap.ActualJointMeasureCharacters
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
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hZE hTrans in
theorem actualGroundUnitaryExtend_move (y:Momentum):
    Commute (actualGroundUnitaryExtend Z hZ hComm hDense hGround) (S.move y):=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  have hEq:(fun v:H=>T (S.move y v))=fun v:H=>S.move y (T v):=by
    apply Continuous.ext_on (actualGroundEval_dense F hDense hGround)
      (T.continuous.comp (S.move y).continuous)
      ((S.move y).continuous.comp T.continuous)
    rintro _ ⟨c,rfl⟩
    change T (S.move y (actualGroundEval (F:=F) (F.vacuum:H) c))=
      S.move y (T (actualGroundEval (F:=F) (F.vacuum:H) c))
    rw [actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualGroundUnitaryExtend_move_column Z hZ hComm hDense hGround hZE hTrans y l]
  apply ContinuousLinearMap.ext
  intro v
  exact congrFun hEq v

include hZE hTrans in
theorem actualGroundUnitaryExtend_U (x:FourMomentum):
    Commute (actualGroundUnitaryExtend Z hZ hComm hDense hGround) (S.U x):=by
  have h:=actualGroundUnitaryExtend_move Z hZ hComm hDense hGround hZE hTrans (jointVector x)
  change Commute _ (S.U (splitPosition (jointVector x))) at h
  rwa [actualJointMeasure_splitVector] at h

#print axioms XuGap.actualGroundUnitaryExtend_move
#print axioms XuGap.actualGroundUnitaryExtend_U
end XuGap
