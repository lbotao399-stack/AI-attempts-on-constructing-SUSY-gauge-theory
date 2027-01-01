import ActualPortPhysicalReflectedSigma432
import ActualPortEmuDressedOriginalInRegion432
/-! The genuine original reflection adjoint of an entire actual physical
PRE word is the anti-reader of this explicit signed-path sigma polynomial.
The original chord parity and the AP seam/scale are retained as exact
scalars, and no reversed ordering or second bilinear contact is inserted.
The paired word uses the literal old reflected-test product. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortPhysicalReflectedSigmaWord432(X:Sheen m B)(U:Skin m B)(i:Axis)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):actualPortGrass432 (Single (CSide m B)):=
  (w.map fun a=>∑f,star (Z a.2 f) • actualPortPhysicalReflectedSigmaLocal432 X U i a.1 f).prod

theorem actualPortPhysicalReflectedSigmaWordEval432(X:Sheen m B)(U:Skin m B)(i:Axis)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortOriginalAntiReader432 X (actualPortPhysicalReflectedSigmaWord432 X U i Z w)=
      theta (YM.CF.Fixed.reflectP (CSide m B) i)
        (actualPortPhysicalPreCARTest432 X (YM.CF.Fixed.reflConfig (CSide m B) i U) Z w):=by
  rw [actualPortPhysicalPreCARTestExpansion432]
  unfold actualPortPhysicalReflectedSigmaWord432
  induction w with
  | nil=>simp [actualPortOriginalAntiReader432,theta_one,cc_one]
  | cons a w ih=>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,actualPortOriginalAntiReaderMul432,theta_mul,ih]
    congr 1
    rw [actualPortOriginalAntiReaderSum432,theta_sum]
    apply Finset.sum_congr rfl
    intro f hf
    rw [actualPortOriginalAntiReaderSmul432,theta_smul,star_star,actualPortPhysicalReflectedSigmaLocalEval432]

def actualPortEmuDirectOriginalSigmaWord432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(R:ℝ)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):actualPortGrass432 (Single (CSide m B)):=
    ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod * actualPortEmuReaderScale432 o R w) •
      actualPortPhysicalToOriginalSigma432 (CSide m B) (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w)

theorem actualPortEmuDirectOriginalSigmaWordEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)
    (t:E)(R:ℝ)(hR:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortOriginalAntiReader432 X (actualPortEmuDirectOriginalSigmaWord432 X o U R d Z w)=
      actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U:=by
  unfold actualPortEmuDirectOriginalSigmaWord432
  rw [actualPortOriginalAntiReaderSmul432,star_mul',actualPortEmuDressedActualLocalOperator432 X o U t R hR ord d Z hZ w]
  rfl

def actualPortEmuReflectedOriginalSigmaWord432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(R:ℝ)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):actualPortGrass432 (Single (CSide m B)):=
    (star (YM.CF.Reflect.chord (actualPortPhysicalWordParity432 w)) *
      (star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*star (actualPortEmuReaderScale432 o R w))) •
      actualPortPhysicalReflectedSigmaWord432 X U i Z w

theorem actualPortEmuReflectedOriginalSigmaWordEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)
    (t:E)(R:ℝ)(hR:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortOriginalAntiReader432 X (actualPortEmuReflectedOriginalSigmaWord432 X o U R i d Z w)=
      YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U:=by
  unfold actualPortEmuReflectedOriginalSigmaWord432 YM.CF.Fixed.reflectTest YM.CF.Reed.reverseW
  rw [actualPortOriginalAntiReaderSmul432,actualPortPhysicalReflectedSigmaWordEval432,
    actualPortEmuDressedActualLocalOperator432 X o (YM.CF.Fixed.reflConfig (CSide m B) i U) t R hR ord d Z hZ w,
    theta_smul,smul_smul,star_mul',star_star]

theorem actualPortEmuReflectedPairOriginalSigmaEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)
    (t:E)(R:ℝ)(hR:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortOriginalAntiReader432 X
      (actualPortEmuReflectedOriginalSigmaWord432 X o U R i d Z w * actualPortEmuDirectOriginalSigmaWord432 X o U R d Z v)=
      YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U *
      actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v U:=by
  rw [actualPortOriginalAntiReaderMul432,actualPortEmuReflectedOriginalSigmaWordEval432 X o U t R hR ord i d Z hZ w,
    actualPortEmuDirectOriginalSigmaWordEval432 X o U t R hR ord d Z hZ v]
end
end Paper
#print axioms Paper.actualPortPhysicalReflectedSigmaWordEval432
#print axioms Paper.actualPortEmuDirectOriginalSigmaWordEval432
#print axioms Paper.actualPortEmuReflectedOriginalSigmaWordEval432
#print axioms Paper.actualPortEmuReflectedPairOriginalSigmaEval432
