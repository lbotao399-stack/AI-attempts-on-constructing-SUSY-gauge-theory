import Recovered.Road
import XuGap.ActualNativeFinitePath

/-! Read the very same ordered adjoint transport in reflected native coordinates. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
open XuGap.ActualMagneticSignedPaths (stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_zero torusShift_add)
open XuGap.ActualNativeFinitePath (gridPath)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one adjoint_mul)
theorem end_turn (l : List Step) (x : Site n) :
    torusShift n (neutralSite n x) (displacement stepVector (l.map turnStep)) =
      neutralSite n (endSite l x) := by
  induction l generalizing x with
  | nil => simp [displacement,torusShift_zero,endSite]
  | cons s l ih =>
    have e : displacement stepVector ((s::l).map turnStep) =
        stepVector (turnStep s) + displacement stepVector (l.map turnStep) := by
      simp [displacement]
    rw [e,← torusShift_add,shift_neighbor,ih,endSite]

theorem path_turn (A : Config n) (l : List Step) (x : Site n) :
    gridPath n (nativeStep (seam A)) (neutralSite n x) (l.map turnStep) =
      colorLift (adMatrix (pathProduct A l x)) := by
  induction l generalizing x with
  | nil => rw [List.map_nil,gridPath,pathProduct,adjoint_one,colorLift_one]
  | cons s l ih =>
    rw [List.map_cons,gridPath,nativeStep_at,shift_neighbor,ih,pathProduct,adjoint_mul,
      colorLift_mul]

#print axioms XuGap.MagneticGrid.Recovered.end_turn
#print axioms XuGap.MagneticGrid.Recovered.path_turn

end XuGap.MagneticGrid.Recovered
end
