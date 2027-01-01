import ActualPortOriginalDressedTargetGenerator432
/-! Full exact local linear and quadratic target polynomials in the
original dressed source basis, including the real contact constant.
The original gain/wind gives the linear scale; quadratic and its
contact share R³. Arbitrary spin/color coefficients are allowed:
the prior exact J inverse already handles lower spin mixing. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalDressedLocalLinear432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order)(f:SpinIdx×Slot→ℂ):
    ∑ i,f i • actualPortOriginalDressedTargetGen432 X o U t R z i.1 i.2 ord=
      (actualPortEmuGain432 R*wind o z) • ∑ i,f i •
        actualPortGrassGen432 (((o+wrap (CSide m B) z,i.1),i.2):Single (CSide m B)):=by
  simp_rw [actualPortOriginalDressedTargetGenExact432,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm]

theorem actualPortOriginalDressedLocalQuadratic432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (hR:0≤R)(z:Cover)(ord:Lattice.Order)(A:Op (SpinIdx×Slot)):
    (∑ i,∑ j,A i j •
      (actualPortOriginalDressedTargetGen432 X o U t R z i.1 i.2 ord*
       actualPortOriginalDressedTargetGen432 X o U t R z j.1 j.2 ord))=
      (R:ℂ)^3 • ∑ i,∑ j,A i j •
        (actualPortGrassGen432 (((o+wrap (CSide m B) z,i.1),i.2):Single (CSide m B))*
         actualPortGrassGen432 (((o+wrap (CSide m B) z,j.1),j.2):Single (CSide m B))):=by
  simp_rw [actualPortOriginalDressedTargetGenExact432,smul_mul_smul_comm,
    actualPortEmuDressingScaleSquare432 o z R hR,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [mul_comm]

theorem actualPortOriginalDressedLocalContact432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (hR:0≤R)(z:Cover)(ord:Lattice.Order)(A:Op (SpinIdx×Slot))(c:ℂ):
    ((∑ i,∑ j,A i j •
      (actualPortOriginalDressedTargetGen432 X o U t R z i.1 i.2 ord*
       actualPortOriginalDressedTargetGen432 X o U t R z j.1 j.2 ord))-(c*(R:ℂ)^3)•1)=
      (R:ℂ)^3 • ((∑ i,∑ j,A i j •
        (actualPortGrassGen432 (((o+wrap (CSide m B) z,i.1),i.2):Single (CSide m B))*
         actualPortGrassGen432 (((o+wrap (CSide m B) z,j.1),j.2):Single (CSide m B))))-c•1):=by
  rw [actualPortOriginalDressedLocalQuadratic432 X o U t R hR z ord A,smul_sub,smul_smul,mul_comm c]
end
end Paper
#print axioms Paper.actualPortOriginalDressedLocalLinear432
#print axioms Paper.actualPortOriginalDressedLocalQuadratic432
#print axioms Paper.actualPortOriginalDressedLocalContact432
