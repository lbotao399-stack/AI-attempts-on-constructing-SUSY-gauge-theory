import ActualPortOriginalPackedMassPhase432
import ActualPortOriginalCenteredMassAnalytic432
import YM.CF.Fock.Glacier
/-! Exact actual original physical centered mass analytic receiver
is the same literal negative-J packed generator under ONE common
native i phase. No formal series or arbitrary gauge-dependent phase. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 900000
variable {B m:Side}
theorem actualPortOriginalPackedMassAnalyticPhase432(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))](r:ℂ):
    let N:=CSide m B
    let s:Finset (Single N):=(Tset N)ᶜ
    let J:=postC X
    let A:=J*(tickA N-((1:Op (Single N))-tickA N))
    twist (quantU (actualPortPackedPhase432 (n:=Single N)))
      (exp (r • actualPortPackedMassB432 s (-J) A))=
      exp (r • actualPortOriginalCenteredMassGenerator432 X):=by
  intro N s J A
  rw [breeze_exp,twist_scalar,actualPortOriginalPackedMassPhase432 X]

theorem actualPortOriginalPackedMassAnalyticRebind432
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))](X:Sheen m B)(r:ℂ):
    let N:=CSide m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let s:Finset (Single N):=(Tset N)ᶜ
    let J:=postC X
    let A:=J*(tickA N-((1:Op (Single N))-tickA N))
    cc (actualPortNativeReaderAlg432 s (J*cutM s)
      (actualPortOriginalMarkedRightSupport432 X)
      (actualPortPhysicalToOriginalSigma432 N (actualPortGrassGaussian432 (r • C))))=
      twist (quantU (actualPortPackedPhase432 (n:=Single N)))
        (exp (star r • actualPortPackedMassB432 s (-J) A)):=by
  intro N C s J A
  rw [actualPortOriginalCenteredMassAnalytic432 X r,actualPortOriginalPackedMassAnalyticPhase432 X (star r)]
end
end Paper
#print axioms Paper.actualPortOriginalPackedMassAnalyticPhase432
#print axioms Paper.actualPortOriginalPackedMassAnalyticRebind432
