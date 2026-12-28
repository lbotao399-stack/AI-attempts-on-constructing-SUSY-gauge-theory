import XuGap.ActualRefinedPairVacuum
import XuGap.ActualCroppedCenteredSum
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
theorem actualPairMoveCore_add (x y:Momentum):S.moveCore (x+y)=S.moveCore x*S.moveCore y:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change S.move (x+y) v=S.move x (S.move y v)
  rw [S.move_add,ContinuousLinearMap.mul_apply]
theorem actualPairMoveCore_zero:S.moveCore 0=1:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change S.move 0 v=v
  rw [S.move_zero,ContinuousLinearMap.one_apply]
theorem actualPairShiftCore_mul (x:Momentum) (A B:Module.End ℂ S.resolution.smooth):
    S.shiftCore x (A*B)=S.shiftCore x A*S.shiftCore x B:=by
  have h:S.moveCore (-x)*S.moveCore x=1:=by
    rw [←actualPairMoveCore_add,neg_add_cancel,actualPairMoveCore_zero]
  unfold JointSpectrum.shiftCore
  calc
    _ = S.moveCore x*A*(S.moveCore (-x)*S.moveCore x)*B*S.moveCore (-x):=by rw [h,mul_one];noncomm_ring
    _ = _ :=by noncomm_ring
theorem actualPairShiftCore_add (x:Momentum) (A B:Module.End ℂ S.resolution.smooth):
    S.shiftCore x (A+B)=S.shiftCore x A+S.shiftCore x B:=by
  unfold JointSpectrum.shiftCore
  noncomm_ring
theorem actualPairShiftCore_shift (x y:Momentum) (A:Module.End ℂ S.resolution.smooth):
    S.shiftCore x (S.shiftCore y A)=S.shiftCore (x+y) A:=by
  unfold JointSpectrum.shiftCore
  rw [actualPairMoveCore_add,neg_add_rev,actualPairMoveCore_add]
  noncomm_ring
theorem actualPairShiftCore_zero (A:Module.End ℂ S.resolution.smooth):S.shiftCore 0 A=A:=by
  simp [JointSpectrum.shiftCore,actualPairMoveCore_zero]

theorem actualSpatialPair_shift (A B:Module.End ℂ S.resolution.smooth) (x y:Spatial):
    actualSpatialPair (S:=S) A B x y=
      S.shiftCore (spaceVector x) (actualSpatialPair (S:=S) A B 0 (y-x)):=by
  unfold actualSpatialPair actualSpatialOdd
  simp only [map_zero,actualPairShiftCore_zero]
  rw [actualPairShiftCore_add,actualPairShiftCore_mul,actualPairShiftCore_mul]
  simp only [actualPairShiftCore_shift,map_sub]
  rw [show spaceVector x + (spaceVector y-spaceVector x)=spaceVector y by abel]


#print axioms XuGap.actualPairMoveCore_add
#print axioms XuGap.actualPairMoveCore_zero
#print axioms XuGap.actualPairShiftCore_mul
#print axioms XuGap.actualPairShiftCore_add
#print axioms XuGap.actualPairShiftCore_shift
#print axioms XuGap.actualPairShiftCore_zero
#print axioms XuGap.actualSpatialPair_shift
end XuGap
