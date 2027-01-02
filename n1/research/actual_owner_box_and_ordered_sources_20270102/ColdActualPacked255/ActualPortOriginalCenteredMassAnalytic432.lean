import ActualPortOriginalCenteredMassGenerator432
import ActualPortNativeReaderAnalyticGaussian432
/-! Actual original physical PRE quadratic becomes its literal analytic
native Fock exponential, with the same selected Sheen charge and
explicit conjugation of the mass coefficient. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 900000
variable {B m:Side}
theorem actualPortOriginalCenteredMassAnalytic432
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))](X:Sheen m B)(r:ℂ):
    let N:=CSide m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
      (actualPortOriginalMarkedRightSupport432 X)
      (actualPortPhysicalToOriginalSigma432 N (actualPortGrassGaussian432 (r • C))))=
      exp (star r • actualPortOriginalCenteredMassGenerator432 X):=by
  dsimp only
  rw [actualPortOriginalCenteredChargeGaussian432]
  let N:=CSide m B
  let s:Finset (Single N):=(Tset N)ᶜ
  let J:=postC X*cutM s
  let A:=postC X*(tickA N-((1:Op (Single N))-tickA N))
  have hr:cc J=J:=by unfold J; rw [cc_mul,actualPortPostCReal432 N X,cut_real]
  exact actualPortNativeReaderAnalyticGaussian432 s J A
    (actualPortOriginalMarkedRightSupport432 X) hr r

end
end Paper
#print axioms Paper.actualPortOriginalCenteredMassAnalytic432
