import ActualPortEmuPhysicalSigmaAlgebra432
import ActualPortPhysicalPreSigmaWord432
import ActualPortSeamMarkedFields432
/-! The exact PRE-sigma physical field used in the original native reader
(no -6 in this polynomial: the ordinary target contact has already
been paid by the auxiliary comparison). Reconstruct the same local
target using original Emu dressed sources and the explicit gain/wind
or R³ scale, then parity-preserving mixing and ordered word product. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}{α:Type*}

def actualPortPhysicalPreDressedGen432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:Cover)(b:SpinIdx)(c:Fin 3)(ord:Lattice.Order):actualPortGrass432 (Single (CSide m B)):=
  ∑ a:Fin 3,actualPortAdjointLightMajoranaIntertwiner432 c a •
    actualPortOriginalDressedTargetGen432 X o U t R z b (0,a) ord

def actualPortPhysicalPreDressedField432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:Cover)(ord:Lattice.Order):ActualPortFieldLight432→actualPortGrass432 (Single (CSide m B))
  | .strength rho sigma b=>∑ a:Fin 3,
      actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) (o+wrap (CSide m B) z) rho sigma a •
        actualPortPhysicalPreDressedGen432 X o U t R z b a ord
  | .bilinear upper=>
      ∑ s:SpinIdx,∑ b:SpinIdx,∑ a:Fin 3,
        actualPortBilinearSpin432 upper s b •
          (actualPortPhysicalPreDressedGen432 X o U t R z s a ord*
           actualPortPhysicalPreDressedGen432 X o U t R z b a ord)

def actualPortEmuPreFieldScale432 {N:Side}(o:Site N)(z:Cover)(R:ℝ)(f:ActualPortFieldLight432):ℂ:=
  if actualPortFieldOdd432 f then actualPortEmuGain432 R*wind o z else (R:ℂ)^3

theorem actualPortEmuPreFieldScaleEq432 {N:Side}(o:Site N)(z:Cover)(R:ℝ)(f:ActualPortFieldLight432):
    actualPortEmuPreFieldScale432 o z R f=
      match f with
      | .strength _ _ _=>actualPortEmuGain432 R*wind o z
      | .bilinear _=>(R:ℂ)^3:=by
  cases f <;> rfl

theorem actualPortEmuPreFieldScaleNonzero432 {N:Side}(o:Site N)(z:Cover)(R:ℝ)(hR:0<R)(f:ActualPortFieldLight432):
    actualPortEmuPreFieldScale432 o z R f≠0:=by
  rw [actualPortEmuPreFieldScaleEq432]
  have hR0:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  cases f with
  | bilinear u=>exact pow_ne_zero _ hR0
  | strength rho sigma b=>
    intro h
    change actualPortEmuGain432 R*wind o z=0 at h
    have hs:=actualPortEmuDressingScaleSquare432 o z R hR.le
    rw [h,zero_mul] at hs
    exact (pow_ne_zero 3 hR0) hs.symm

theorem actualPortPhysicalPreDressedGenScale432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:Cover)(b:SpinIdx)(c:Fin 3)(ord:Lattice.Order):
    actualPortPhysicalPreDressedGen432 X o U t R z b c ord=
      (actualPortEmuGain432 R*wind o z) • actualPortPhysicalToOriginalSigma432 (CSide m B)
        (actualPortGrassGen432 (o+wrap (CSide m B) z,b,c)):=
  actualPortPhysicalDressedGenerator432 X o U t R z b c ord

theorem actualPortPhysicalPreDressedLocalField432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)(hR:0≤R)
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:Cover)(ord:Lattice.Order)(f:ActualPortFieldLight432):
    actualPortPhysicalPreDressedField432 X o U t R z ord f=
      actualPortEmuPreFieldScale432 o z R f •
      actualPortPhysicalToOriginalSigma432 (CSide m B)
        (actualPortPhysicalPreSigmaLocal432 (actualPortNativeGaugeField432 U) (o+wrap (CSide m B) z) f):=by
  rw [actualPortEmuPreFieldScaleEq432]
  cases f with
  | strength rho sigma b =>
    simp only [actualPortPhysicalPreDressedField432,actualPortPhysicalPreSigmaLocal432,
      actualPortPhysicalPreDressedGenScale432,actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,Finset.smul_sum,smul_smul]
    apply sum_congr rfl
    intro a ha
    rw [mul_comm]
  | bilinear upper =>
    simp only [actualPortPhysicalPreDressedField432,actualPortPhysicalPreSigmaLocal432,
      actualPortPhysicalPreDressedGenScale432,actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,actualPortPhysicalSigmaMul432,smul_mul_smul_comm,
      actualPortEmuDressingScaleSquare432 o z R hR,Finset.smul_sum,smul_smul]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro a ha
    rw [mul_comm]

theorem actualPortEmuPhysicalPreMixedField432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)(hR:0≤R)
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:Cover)(ord:Lattice.Order)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (f:ActualPortFieldLight432):
    (∑g,Z f g • actualPortPhysicalPreDressedField432 X o U t R z ord g)=
      actualPortEmuPreFieldScale432 o z R f • actualPortPhysicalToOriginalSigma432 (CSide m B)
        (∑g,Z f g • actualPortPhysicalPreSigmaLocal432 (actualPortNativeGaugeField432 U)
          (o+wrap (CSide m B) z) g):=by
  simp_rw [actualPortPhysicalPreDressedLocalField432 X o U t R hR z ord,
    actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro g hg
  by_cases h:actualPortFieldOdd432 f=actualPortFieldOdd432 g
  · simp only [actualPortEmuPreFieldScale432,h,mul_comm]
  · simp [hZ f g h]

theorem actualPortEmuPhysicalPreWholeWord432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)(hR:0≤R)
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (z:α→Cover)(ord:α→Lattice.Order)(f:α→ActualPortFieldLight432)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)(l:List α):
    (l.map fun i=>∑g,Z (f i) g • actualPortPhysicalPreDressedField432 X o U t R (z i) (ord i) g).prod=
      (l.map fun i=>actualPortEmuPreFieldScale432 o (z i) R (f i)).prod •
      actualPortPhysicalToOriginalSigma432 (CSide m B)
        (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z
          (l.map fun i=>(o+wrap (CSide m B) (z i),f i))):=by
  induction l with
  | nil=>simp [actualPortPhysicalPreSigmaWord432,actualPortPhysicalToOriginalSigma432]
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,actualPortEmuPhysicalPreMixedField432 X o U t R hR (z i) (ord i) Z hZ,
      ih,actualPortPhysicalPreSigmaWord432,actualPortPhysicalSigmaMul432,smul_mul_smul_comm]
end
end Paper
#print axioms Paper.actualPortEmuPreFieldScaleEq432
#print axioms Paper.actualPortEmuPreFieldScaleNonzero432
#print axioms Paper.actualPortPhysicalPreDressedGenScale432
#print axioms Paper.actualPortPhysicalPreDressedLocalField432
#print axioms Paper.actualPortEmuPhysicalPreMixedField432
#print axioms Paper.actualPortEmuPhysicalPreWholeWord432
