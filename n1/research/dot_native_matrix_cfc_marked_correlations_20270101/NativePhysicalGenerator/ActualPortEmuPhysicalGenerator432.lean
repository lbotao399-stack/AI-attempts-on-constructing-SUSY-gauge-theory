import ActualPortOriginalAuxPhysicalPolynomial432
import ActualPortOriginalDressedTargetLocal432
import ActualPortMarkedStrength432
/-! Literal physical target color-basis generator and its actual
original Single sigma coordinate, expressed by the exact dressed Emu
generator reconstruction. No implicit spin or color label identification. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPortPhysicalSigmaGenerator432(N:Side)[LinearOrder (Tx N (Fin 3))]
    (x:Site N)(b:SpinIdx)(c:Fin 3):
    actualPortPhysicalToOriginalSigma432 N (actualPortGrassGen432 (x,b,c))=
      ∑a:Fin 3,actualPortAdjointLightMajoranaIntertwiner432 c a •
        actualPortGrassGen432 (((x,b),(0,a)):Single N):=by
  unfold actualPortPhysicalToOriginalSigma432
  rw [actualPortMarkedGeneratorTransport432,map_sum]
  simp_rw [map_smul,actualPortExteriorReindexGen432]
  rfl

variable {m B:Side}

theorem actualPortPhysicalDressedGenerator432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:Cover)(b:SpinIdx)(c:Fin 3)(ord:Lattice.Order):
    (∑ a:Fin 3,actualPortAdjointLightMajoranaIntertwiner432 c a •
      actualPortOriginalDressedTargetGen432 X o U t R z b (0,a) ord)=
      (actualPortEmuGain432 R*wind o z) •
      actualPortPhysicalToOriginalSigma432 (CSide m B)
        (actualPortGrassGen432 (o+wrap (CSide m B) z,b,c)):=by
  rw [actualPortPhysicalSigmaGenerator432]
  simp_rw [actualPortOriginalDressedTargetGenExact432,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro a ha
  rw [mul_comm]

end
end Paper
#print axioms Paper.actualPortPhysicalSigmaGenerator432
#print axioms Paper.actualPortPhysicalDressedGenerator432
