import ActualOldPhysicalBorelAmbientJets432
/-! Literal original actual ambient physical array, completed H
and input slope, totalized actual inverse and velocity Borel.
No independent reverse variables sampled; true U and U^-1. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFrameRowMinimizer851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
variable {K:Type*}[MeasurableSpace K]
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A" => ActualFrameInput n
local notation "Z" => FrameVec I
local notation "F" => ActualOldFrameAmbient432 n

theorem actualOldAmbientVelocityBorel432(W:ActualFramePairRoutes n I J)
    (f:K→F)(z:K→Z)(b:A)(hf:Measurable f)(hz:Measurable z):
    Measurable (fun k=>actualOldAmbientVelocity432 (f k) W (z k) b):=by
  have hH:=actualOldAmbientJacobianBorel432 W f (fun _=>0) z hf measurable_const hz
  have hHi:=actualOldBorelRealMatrixInverse432.comp hH
  have hB:=actualOldAmbientInputSlopeBorel432 W f (fun _=>0) z b hf measurable_const hz
  apply measurable_pi_iff.mpr
  intro i
  simp only [actualOldAmbientVelocity432,Pi.neg_apply,Matrix.mulVec,dotProduct]
  exact (Finset.measurable_sum _ (fun j _=>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hHi)).mul
      ((measurable_pi_apply j).comp hB))).neg

theorem actualOldPhysicalVelocityBorel432(N:ℕ+)[NeZero N.val]
    (W:ActualFramePairRoutes N.val I J)(U:K→Config N.val)(z:K→FrameVec I)
    (b:ActualFrameInput N.val)(hU:Measurable U)(hz:Measurable z):
    Measurable (fun k=>actualFirstReferenceFrameVelocity432 N (U k) W (z k) b):=by
  simpa only [actualOldAmbientVelocityPhysical432] using
    actualOldAmbientVelocityBorel432 W (fun k=>actualOldFrameAmbientPhysical432 (U k)) z b
      (actualOldPhysicalAmbientMeasurable432.comp hU) hz

theorem actualOldPhysicalPathBorel432(x:Site n)(p:List Step)(U:K→Config n)(a:K→A)
    (hU:Measurable U)(ha:Measurable a):
    Measurable (fun k=>actualFramePathMatrix (U k) (a k) x p):=by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simpa only [actualOldAmbientPathPhysical432] using
    (actualOldAmbientContinuousComposeBorel432 (n:=n) (I:=Unit)
      (fun az:F×(A×FrameVec Unit)=>actualOldAmbientPathMatrix432 az.1 az.2.1 x p i j)
      (actualOldAmbientPathEntrySmooth432 (I:=Unit) x p i j).continuous
      (fun k=>actualOldFrameAmbientPhysical432 (U k)) a (fun _=>0)
      (actualOldPhysicalAmbientMeasurable432.comp hU) ha measurable_const)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalVelocityBorel432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalPathBorel432
