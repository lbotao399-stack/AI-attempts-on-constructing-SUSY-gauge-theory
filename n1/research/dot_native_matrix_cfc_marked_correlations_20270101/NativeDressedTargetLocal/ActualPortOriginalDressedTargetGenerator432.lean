import ActualPortOriginalBareSigmaBasis432
import ActualPortEmuStrengthSource432
/-! Complete local target generator reconstruction from the actual
Emu dressed readers. First undo the native lower J rotation (exact
site-local spin/color coefficients), then undo the actual matter
transporter on each spin. Original gain and AP wind remain explicit,
without division. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {m B:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortOriginalDressedTargetGen432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(a:Slot)(ord:Lattice.Order):actualPortGrass432 (Single (CSide m B)):=
  let N:=CSide m B
  let y:=o+wrap N z
  let j:Single N:=((y,b),a)
  let J:=postC X*cutM (Tset N)ᶜ
  let g:=(travel U (node o) (leap z ord))⁻¹*t
  ∑ c:SpinIdx,∑ d:Slot,
    (∑ i:Slot,actualPortEmuInverseSourceColor432 c g d i*
      actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j) •
        actualPortEmuDressedSigmaLeg432 J o U t R z c d ord

theorem actualPortOriginalDressedTargetGenExact432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(a:Slot)(ord:Lattice.Order):
    actualPortOriginalDressedTargetGen432 X o U t R z b a ord=
      (actualPortEmuGain432 R*wind o z) •
        actualPortGrassGen432 (((o+wrap (CSide m B) z,b),a):Single (CSide m B)):=by
  let N:=CSide m B
  let y:=o+wrap N z
  let j:Single N:=((y,b),a)
  let J:=postC X*cutM (Tset N)ᶜ
  let g:=(travel U (node o) (leap z ord))⁻¹*t
  have hspin(c:SpinIdx):
      (∑ d:Slot,(∑ i:Slot,actualPortEmuInverseSourceColor432 c g d i*
          actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j) •
          actualPortEmuDressedSigmaLeg432 J o U t R z c d ord)=
      (actualPortEmuGain432 R*wind o z) • ∑ i:Slot,
        actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j •
          actualPortEmuBareSigmaLeg432 J y c i:=
    actualPortEmuStrengthSource432 J o U t R z c ord
      (fun i=>actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j)
  change (∑ c,∑ d,(∑ i,actualPortEmuInverseSourceColor432 c g d i*
    actualPortOriginalSigmaBasisCoeff432 X ((y,c),i) j) •
    actualPortEmuDressedSigmaLeg432 J o U t R z c d ord)=_
  simp_rw [hspin,←Finset.smul_sum]
  exact congrArg ((actualPortEmuGain432 R*wind o z) • ·)
    (actualPortOriginalLocalSigmaBasisInverse432 X j)

end
end Paper
#print axioms Paper.actualPortOriginalDressedTargetGenExact432
