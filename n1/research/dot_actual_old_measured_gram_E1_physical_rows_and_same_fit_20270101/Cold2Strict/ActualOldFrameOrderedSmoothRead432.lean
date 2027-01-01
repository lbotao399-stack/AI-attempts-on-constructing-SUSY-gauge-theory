import ActualOldFrameYSmoothFromJoint432
import ActualOldFrameVelocityGauge432

/-! Actual ordered frame scalar and completed Y differentiable
with respect to literal physical input/frame, on same table. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I

theorem actualOldFrameObjectiveFrameDiff432(U:Config n)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):
    DifferentiableAt ℝ (fun z'=>actualFrameObjective U W a z') z:=by
  have hs:ContDiff ℝ ⊤ (fun az:A×Z=>actualFrameObjective U W az.1 az.2):=
    actualOldFrameObjectiveSmooth432 U W
  have hm:ContDiff ℝ ⊤ (fun z:Z=>(a,z)):=by fun_prop
  exact ((hs.comp hm).differentiable (by simp)) z

theorem actualOldFrameYFrameDiff432(U:Config n)(W:ActualFramePairRoutes n I J)(a:A)(z:Z):
    DifferentiableAt ℝ (fun z'=>actualFrameY U W a z') z:=by
  have hs:ContDiff ℝ ⊤ (fun az:A×Z=>actualFrameY U W az.1 az.2):=actualOldFrameYSmooth432 U W
  have hm:ContDiff ℝ ⊤ (fun z:Z=>(a,z)):=by fun_prop
  exact ((hs.comp hm).differentiable (by simp)) z

theorem actualOldFrameYInputLineDeriv432(U:Config n)(W:ActualFramePairRoutes n I J)(b:A)(z:Z):
    HasDerivAt (fun t:ℝ=>actualFrameY U W (t • b) z)
      (fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1) 0:=by
  have hs:ContDiff ℝ ⊤ (fun az:A×Z=>actualFrameY U W az.1 az.2):=actualOldFrameYSmooth432 U W
  have hm:ContDiff ℝ ⊤ (fun t:ℝ=>(t • b,z)):=by fun_prop
  exact ((hs.comp hm).differentiable (by simp) 0).hasDerivAt

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameYFrameDiff432
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameYInputLineDeriv432
