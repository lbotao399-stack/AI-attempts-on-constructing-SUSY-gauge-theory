import ActualOldAmbientContinuousComposeBorel432
import ActualOldPhysicalBorelAmbientCore432
/-! Literal original actual ambient physical array, completed H
and input slope, totalized actual inverse and velocity Borel.
No independent reverse variables sampled; true U and U^-1. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFrameRowMinimizer851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
variable {K:Type*}[MeasurableSpace K]
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A" => ActualFrameInput n
local notation "Z" => FrameVec I
local notation "F" => ActualOldFrameAmbient432 n

theorem actualOldAmbientJacobianBorel432(W:ActualFramePairRoutes n I J)
    (f:K→F)(a:K→A)(z:K→Z)(hf:Measurable f)(ha:Measurable a)(hz:Measurable z):
    Measurable (fun k=>actualOldAmbientJacobian432 (f k) W (a k) (z k)):=by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact actualOldAmbientContinuousComposeBorel432 (n:=n) (I:=I)
    (fun p:F×(A×Z)=>actualOldAmbientJacobian432 p.1 W p.2.1 p.2.2 i j)
    (actualOldAmbientJacobianEntrySmooth432 W i j).continuous f a z hf ha hz

theorem actualOldAmbientInputSlopeBorel432(W:ActualFramePairRoutes n I J)
    (f:K→F)(a:K→A)(z:K→Z)(b:A)(hf:Measurable f)(ha:Measurable a)(hz:Measurable z):
    Measurable (fun k=>actualOldAmbientInputSlope432 (f k) W (a k) (z k) b):=by
  exact actualOldAmbientContinuousComposeBorel432 (n:=n) (I:=I)
    (fun p:F×(A×Z)=>actualOldAmbientInputSlope432 p.1 W p.2.1 p.2.2 b)
    (actualOldAmbientInputSlopeSmooth432 W b).continuous f a z hf ha hz


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientJacobianBorel432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientInputSlopeBorel432
