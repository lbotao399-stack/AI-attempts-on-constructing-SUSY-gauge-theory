import XuGap.ActualGroundUnitaryExtensionAdjointFull
import XuGap.ActualSectorsSameRead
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
theorem actualGroundUnitaryExtend_smooth (v:S.resolution.smooth):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (v:H)∈S.resolution.smooth:=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  intro m
  obtain ⟨C,hC⟩:=v.property m
  refine ⟨‖T‖*C,fun j=>?_⟩
  have hc : Commute T (S.resolution.band j):=
    actualSectorsReadComm S T (actualGroundUnitaryExtend_U Z hZ hComm hDense hGround hZE hTrans) (slice_bounded j)
  rw [←ContinuousLinearMap.mul_apply,←hc.eq,ContinuousLinearMap.mul_apply]
  calc
    _≤(1+(j:ℝ))^m*(‖T‖*‖S.resolution.band j v‖):=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)
    _=‖T‖*((1+(j:ℝ))^m*‖S.resolution.band j v‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (hC j) (norm_nonneg _)

#print axioms XuGap.actualGroundUnitaryExtend_smooth
end XuGap
