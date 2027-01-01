import ActualPortOriginalAuxPhysicalPolynomial432
import ActualPortChargeGaussianReindex432
/-! Exact physical quadratic mass Gaussian in the original native
Single/helix sigma basis, with original grading sign.  This is a basis
reentry only, not yet the independently named old packed mass action. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {B m:Side}
theorem actualPortOriginalCenteredChargeGaussian432
    [LinearOrder (Tx (CSide m B) (Fin 3))](X:Sheen m B)(r:ℂ):
    let N:=CSide m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    actualPortPhysicalToOriginalSigma432 N (actualPortGrassGaussian432 (r • C))=
      actualPortGrassGaussian432 (r •
        (postC X*(tickA N-((1:Op (Single N))-tickA N)))):=by
  dsimp only
  let N:=CSide m B
  let S:Op (Tx N (Fin 3)):=(actualPortColorChange432 N actualPortMajoranaColorUnit432).val
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  let A0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
    (Cfield (hook X ∘ node)*spin N Slot grading)
  let f:=actualPortPhysicalSingleEquiv432 N
  have hA:Sᵀ*C*S=A0:=actualPortFullChiralCongruence432 N (hook X ∘ node)
  have hR:actualIndexReindex432 f.symm A0=
      postC X*(tickA N-((1:Op (Single N))-tickA N)):=actualPortOriginalChargeReindex432 X
  unfold actualPortPhysicalToOriginalSigma432
  change actualPortExteriorReindex432 f
    (ExteriorAlgebra.map Sᵀ.toLin' (actualPortGrassGaussian432 (r • C)))=_
  exact actualPortChargeGaussianReindex432 S C A0 f
    (postC X*(tickA N-((1:Op (Single N))-tickA N))) r hA hR


end
end Paper
#print axioms Paper.actualPortOriginalCenteredChargeGaussian432
