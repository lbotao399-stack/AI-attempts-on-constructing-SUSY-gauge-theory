import ActualPortOriginalReflectedPhysicalPairFiber432
/-! The target CFC whole reflected auxiliary ratio uses exactly the
same ordinary unmarked target denominator up to the one fixed nonzero
auxiliary block orientation. Empty polynomial is literally one.
No interacting partition nonzero or marked ordinary replacement. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 750000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalReflectedPhysicalPairEmpty432 (X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)
    (R:ℝ)(i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortOriginalReflectedPhysicalPairPolynomial432 X o U R i d Z [] []=1:=by
  simp only [actualPortOriginalReflectedPhysicalPairPolynomial432,actualPortOriginalToPhysicalSigma432,
    actualPortEmuReflectedOriginalSigmaWord432,actualPortEmuDirectOriginalSigmaWord432,
    actualPortPhysicalReflectedSigmaWord432,actualPortPhysicalPreSigmaWord432,actualPortPhysicalToOriginalSigma432,
    actualPortPhysicalWordParity432,actualPortEmuReaderScale432,YM.CF.Reflect.chord,
    List.map_nil,List.prod_nil,map_one,star_one,mul_one,one_mul,one_smul,Bool.false_eq_true,if_false]

end
end Paper
#print axioms Paper.actualPortOriginalReflectedPhysicalPairEmpty432
