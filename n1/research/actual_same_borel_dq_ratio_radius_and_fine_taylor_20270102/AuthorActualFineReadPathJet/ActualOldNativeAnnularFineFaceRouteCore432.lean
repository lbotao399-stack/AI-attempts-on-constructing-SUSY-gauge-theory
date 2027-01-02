import ActualOldNativeDirectFaceReadCoreRebound432
import OriginalActualPhysicalRowsBuild851
import OriginalActualNativeSignedPathStokes948
import OriginalActualNativeFaceSelectorBall851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAnnularFineFaceRoute432(U:Config n)(x:Site n)(μ ν:Fin 4):
    signedTransport U x (nativeSelectedFaceRoute μ ν)=plaquetteGroup U x μ ν:=by
  simp only [nativeSelectedFaceRoute,signedTransport,stepUnit,stepEnd]
  rw [←XuGap.ActualNativeSignedPathStokes948.advance_retreat_comm (advance x μ) μ ν,
    retreat_advance,retreat_advance]
  unfold plaquetteGroup
  group

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineFaceRoute432
