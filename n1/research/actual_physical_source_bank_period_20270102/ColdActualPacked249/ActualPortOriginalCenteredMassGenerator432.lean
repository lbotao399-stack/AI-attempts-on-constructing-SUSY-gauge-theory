import ActualPortOriginalCenteredChargeGaussian432
import ActualPortNativeReaderGaussian432
/-! Exact finite mass operator of the actual old anti-reader, after
literal physical charge basis transport.  The named mass generator
is the same finite polynomial read, with explicit star on r; its
identification with the independent packed relative creation basis is
a separate phase/coordinate question. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {B m:Side}

def actualPortOriginalCenteredMassGenerator432(X:Sheen m B):FC (Single (CSide m B)):=
  let N:=CSide m B
  let s:Finset (Single N):=(Tset N)ᶜ
  let J:=postC X*cutM s
  let A:=postC X*(tickA N-((1:Op (Single N))-tickA N))
  (1/2:ℂ) • ∑i,∑j,star (A i j) •
    (actualPortNativeFourierOp432 s J i*actualPortNativeFourierOp432 s J j)

theorem actualPortOriginalCenteredMassOperator432
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))](X:Sheen m B)(r:ℂ):
    let N:=CSide m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
      (actualPortOriginalMarkedRightSupport432 X)
      (actualPortPhysicalToOriginalSigma432 N (actualPortGrassGaussian432 (r • C))))=
      ∑k∈Finset.range (Fintype.card (Single N)+1),
        (k.factorial:ℂ)⁻¹ • (star r • actualPortOriginalCenteredMassGenerator432 X)^k:=by
  dsimp only
  rw [actualPortOriginalCenteredChargeGaussian432]
  let N:=CSide m B
  let s:Finset (Single N):=(Tset N)ᶜ
  let J:=postC X*cutM s
  let A:=postC X*(tickA N-((1:Op (Single N))-tickA N))
  have hr:cc J=J:=by unfold J; rw [cc_mul,actualPortPostCReal432 N X,cut_real]
  exact actualPortNativeReaderGaussian432 s J A
    (actualPortOriginalMarkedRightSupport432 X) hr r

end
end Paper
#print axioms Paper.actualPortOriginalCenteredMassOperator432
