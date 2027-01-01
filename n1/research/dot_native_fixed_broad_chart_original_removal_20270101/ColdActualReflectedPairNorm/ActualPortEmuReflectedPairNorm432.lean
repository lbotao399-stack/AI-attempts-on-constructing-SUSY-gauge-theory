import ActualPortEmuSourceOperatorNorm432
import ActualPortEmuDressedOriginalInRegion432
import YM.CF.Scroll.Loma
/-! Actual physical reflected pair operator norm, using the original
unitary particle-hole theta involution and exact scaled direct PRE
operator. This is a fixed field word bound, not a derivative, fitted
trajectory or reflected expectation factorization. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scroll Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortFixedThetaNorm432 {n:Type*}[LinearOrder n][Fintype n](P:UNI n)(A:FC n):
    ‖theta P A‖=‖A‖:=by
  unfold theta
  rw [twist_norm,norm_cc]

theorem actualPortFixedReflectTestNorm432 {N:Side}(i:Axis)(b:Bool)(F:YM.CF.Fixed.Test N)(U:Bkg (More N)):
    ‖YM.CF.Fixed.reflectTest i b F U‖=‖F (YM.CF.Fixed.reflConfig N i U)‖:=by
  unfold YM.CF.Fixed.reflectTest YM.CF.Reed.reverseW
  rw [norm_smul,actualPortFixedThetaNorm432]
  have h:‖YM.CF.Reflect.chord b‖=1:=by cases b <;> simp [YM.CF.Reflect.chord]
  rw [h,one_mul]

theorem actualPortEmuDressedScaledNorm432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)
    (R:ℝ)(hR:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    ‖actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U‖≤
      ‖actualPortEmuReaderScale432 o R w‖*((w.map fun a=>actualPortEmuMixedCoeffBudget432 Z a.2).prod):=by
  rw [actualPortEmuDressedActualLocalOperator432 X o U t R hR ord d Z hZ w,norm_smul,norm_mul,norm_star,norm_star,
    actualPortWordSeamSignNorm432,one_mul]
  exact mul_le_mul_of_nonneg_left
    (actualPortPhysicalPreCARWordNormBound432 X o U t ord d Z hZ w) (norm_nonneg _)

theorem actualPortEmuDressedReflectedPairNorm432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)
    (R:ℝ)(hR:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    ‖YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
      (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U *
      actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v U‖≤
      (‖actualPortEmuReaderScale432 o R w‖*((w.map fun a=>actualPortEmuMixedCoeffBudget432 Z a.2).prod)) *
      (‖actualPortEmuReaderScale432 o R v‖*((v.map fun a=>actualPortEmuMixedCoeffBudget432 Z a.2).prod)):=by
  apply (norm_mul_le ..).trans
  rw [actualPortFixedReflectTestNorm432]
  exact mul_le_mul (actualPortEmuDressedScaledNorm432 X o (YM.CF.Fixed.reflConfig (CSide m B) i U) t R hR ord d Z hZ w)
    (actualPortEmuDressedScaledNorm432 X o U t R hR ord d Z hZ v) (norm_nonneg _) (le_trans (norm_nonneg _) 
      (actualPortEmuDressedScaledNorm432 X o (YM.CF.Fixed.reflConfig (CSide m B) i U) t R hR ord d Z hZ w))
end
end Paper
#print axioms Paper.actualPortFixedThetaNorm432
#print axioms Paper.actualPortFixedReflectTestNorm432
#print axioms Paper.actualPortEmuDressedScaledNorm432
#print axioms Paper.actualPortEmuDressedReflectedPairNorm432
