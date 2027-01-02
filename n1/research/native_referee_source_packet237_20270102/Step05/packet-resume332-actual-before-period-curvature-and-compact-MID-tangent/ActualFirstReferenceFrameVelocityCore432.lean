import ActualFrameFlatProjectedY432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact original declaration subsection from ActualOldFrameVelocityGauge432, coimport-safe with literal raw compact graph. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualFirstReferenceFrameVelocity432
    (Ubar:Config N.val)(W:ActualFramePairRoutes N.val I J)
    (z:FrameVec I)(b:ActualFrameInput N.val):FrameVec I:=
  let H:=actualFrameJacobian Ubar W 0 z;
  -(H⁻¹ *ᵥ (fderiv ℝ (fun t:ℝ=>actualFrameY Ubar W (t • b) z) 0 1))


end
end Step17Source.Occupied.HardTwo
