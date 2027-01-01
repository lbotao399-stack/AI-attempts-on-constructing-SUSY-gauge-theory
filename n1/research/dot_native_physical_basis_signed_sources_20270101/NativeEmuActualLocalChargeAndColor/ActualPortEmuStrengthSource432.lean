import ActualPortEmuColorUndo432
import ActualPortEmuChiralPairSource432
/-! A local color-coefficient source, such as the native strength-gluino
field after exact color-basis reindex, is recovered from the actual Emu
dressed legs using the actual inverse transporter. We retain the AP
wind and gain explicitly and allow any coefficient f, with no division
and no physical-local equality for a different path. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}

theorem actualPortEmuScaleLinear432{A:Type*}[AddCommMonoid A][Module ℂ A](c:ℂ)(f:Slot→ℂ)(X:Slot→A):
    ∑i,f i•(c•X i)=c•∑i,f i•X i:=by
  simp_rw [Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm]

def actualPortEmuInverseSourceColor432(b:SpinIdx)(g:E):Op Slot:=
  if b∉plusHalf then star (matter g).val else cc (star (matter g).val)

theorem actualPortEmuStrengthSource432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(ord:Lattice.Order)(f:Slot→ℂ):
    let g:=(travel U (node o) (leap z ord))⁻¹*t
    (∑c,(∑i,actualPortEmuInverseSourceColor432 b g c i*f i) •
      actualPortEmuDressedSigmaLeg432 J o U t R z b c ord)=
      (actualPortEmuGain432 R*wind o z) • ∑i,f i •
        actualPortEmuBareSigmaLeg432 J (o+wrap N z) b i:=by
  intro g
  simp_rw [actualPortEmuDressedSigmaLegExpand432]
  rw [actualPortEmuScaleLinear432]
  unfold actualPortEmuInverseSourceColor432
  by_cases h:b∉plusHalf
  · simp only [h,if_true]
    exact congrArg ((actualPortEmuGain432 R*wind o z) • ·)
      (actualPortEmuMatterColorUndo432 g f (actualPortEmuBareSigmaLeg432 J (o+wrap N z) b))
  · simp only [h,if_false]
    exact congrArg ((actualPortEmuGain432 R*wind o z) • ·)
      (actualPortEmuConjugateMatterColorUndo432 g f (actualPortEmuBareSigmaLeg432 J (o+wrap N z) b))
end
end Paper
#print axioms Paper.actualPortEmuScaleLinear432
#print axioms Paper.actualPortEmuStrengthSource432
