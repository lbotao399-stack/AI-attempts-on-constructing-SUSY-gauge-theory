import ActualPortNativeReflectFourierClosed432
import ActualPortNativeReflectReadoutEntry432
/-! Exact original Fourier reflection reduced to native one-sum on
the actual postC cut and reflectP. No arbitrary selector or support
premise; cut supports from actual charge data. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 250000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalReflectClosed432(X:Sheen m B)(a:Axis)(i k:Single (CSide m B)):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let J:=postC X*cutM s
    let P:=YM.CF.Fixed.reflectP N a
    actualPortNativeReflectFourierCoeff432 s J P i k=
      if i∈s then -Complex.I*(∑j,star (J i j)*P.val k j)
      else -Complex.I*(∑l,star (P.val l i)*J l k):=by
  intro N s J P
  have hB:Commute (cutM sᶜ) (postC X):=by unfold s;rw [compl_compl];exact stoneQ X
  have hB0:=actualPortMarkedComplementCommute432 s (postC X) hB
  have hLeft:∀i j:Single N,i∉s→J i j=0:=by
    intro i j hi
    change (postC X*cutM s) i j=0
    rw [←hB0.eq,cutM,Matrix.diagonal_mul]
    simp [hi]
  exact actualPortNativeReflectFourierClosed432 s J P (actualPortOriginalMarkedRightSupport432 X) hLeft
    (actualPortOriginalReflectCutFlip432 N a) i k
end
end Paper
#print axioms Paper.actualPortOriginalReflectClosed432
