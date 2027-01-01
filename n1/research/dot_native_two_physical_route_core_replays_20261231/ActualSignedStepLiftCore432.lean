import OriginalActualNativeCanonicalLiftPath851

noncomputable section
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851

def actualSignedStepLift432 : Step→LiftVector
  | .inl j=>Pi.single j 1
  | .inr j=>Pi.single j (-1)

/-- One literal signed unit step is its canonical lift route,
not an equality only modulo the physical period. -/
theorem actualCanonicalRouteUnitStep432 (s:Step):
    canonicalRoute (actualSignedStepLift432 s)=[s]:=by
  rcases s with j|j <;> fin_cases j <;>
    simp [actualSignedStepLift432,canonicalRoute,axisRoute,Pi.single_apply]

end XuGap.ActualNativePathEdit948
