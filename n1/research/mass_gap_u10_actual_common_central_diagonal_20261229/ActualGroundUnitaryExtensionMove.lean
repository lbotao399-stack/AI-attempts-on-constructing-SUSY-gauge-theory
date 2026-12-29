import XuGap.ActualGroundUnitaryExtensionIsom
import XuGap.ActualGroundWordTranslate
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
theorem actualGroundUnitaryExtend_move_column (y:Momentum) (l:List (ActualGroundAtom F)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (S.move y (actualGroundAtomColumn l F.vacuum))=
      S.move y (actualGroundUnitaryExtend Z hZ hComm hDense hGround
        (actualGroundAtomColumn l F.vacuum)):=by
  have h0:S.cut 0 (Z F.vacuum)=Z F.vacuum:=congrArg (fun T:H→L[ℂ]H=>T F.vacuum) hZE
  let η:S.resolution.smooth:=(S.input 0).includeBand (Z F.vacuum)
  have hη:S.cut 0 (η:H)=(η:H):=by change S.cut 0 (S.cut 0 (Z F.vacuum))=S.cut 0 (Z F.vacuum); simp only [h0]
  let v:S.resolution.smooth:=(S.input 0).includeBand F.vacuum
  have hv:S.cut 0 (v:H)=(v:H):=by change S.cut 0 (S.cut 0 (F.vacuum:H))=S.cut 0 (F.vacuum:H); simp only [hGround]
  have hηfix:S.translate y η=η:=Subtype.ext (S.fixed_of_ground hη (splitPosition y))
  have hvfix:S.translate y v=v:=Subtype.ext (S.fixed_of_ground hv (splitPosition y))
  have h1:S.move y (actualGroundAtomColumn l F.vacuum)=
      actualGroundAtomColumn (l.map fun A=>A.shift y) F.vacuum:=by
    rw [actualGroundAtomColumn_apply,actualGroundAtomColumn_apply]
    have h:=actualGroundWord_shift_act F hTrans l y v
    rw [hvfix] at h
    exact congrArg Subtype.val h
  rw [h1,actualGroundUnitaryExtend_column,actualGroundUnitaryExtend_column]
  rw [actualGroundAtomColumn_apply,actualGroundAtomColumn_apply]
  have h:=actualGroundWord_shift_act F hTrans l y η
  rw [hηfix] at h
  exact (congrArg Subtype.val h).symm

#print axioms XuGap.actualGroundUnitaryExtend_move_column
end XuGap
