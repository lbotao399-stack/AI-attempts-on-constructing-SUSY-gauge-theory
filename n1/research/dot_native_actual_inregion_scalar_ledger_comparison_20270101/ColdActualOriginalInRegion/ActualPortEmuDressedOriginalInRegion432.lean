import ActualPortPhysicalCARLocalGauge432
import ActualPortEmuDressedOriginalMatterSupport432
import ActualPortEmuDressedPhysicalContinuity432
import YM.CF.Fixed.Fine
/-! The actual original weighted physical PRE FC test supplies all four
fields of the original Fixed.InRegion predicate, on its exact finite
physical gauge read roster. This is not merely a local support condition
or an abstract gauge-equivariance premise. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPhysicalPreCARWordGauge432(X:Sheen m B)(U:Skin m B)(g:Site (More (CSide m B))→E)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortPhysicalPreCARTest432 X (gauge g U) Z w=
      twist (quantU (tradew (CSide m B) g)) (actualPortPhysicalPreCARTest432 X U Z w):=by
  rw [actualPortPhysicalPreCARTestExpansion432,actualPortPhysicalPreCARTestExpansion432]
  induction w with
  | nil=>
    change (1:Op (Finset (Single (CSide m B))))=twist (quantU (tradew (CSide m B) g)) (1:Op (Finset (Single (CSide m B))))
    rw [twist_formula,mul_one,(quantU (tradew (CSide m B) g)).property.2]
  | cons a w ih=>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,←ih]
    simp_rw [map_sum,twist_scalar,actualPortPhysicalPreCARLocalGauge432]

theorem actualPortEmuDressedPhysicalWordGauge432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(g:Site (More (CSide m B))→E)
    (t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w (gauge g U)=
      twist (quantU (tradew (CSide m B) g)) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U):=by
  rw [actualPortEmuDressedActualLocalOperator432 X o (gauge g U) t R hR ord d Z hZ w,
    actualPortEmuDressedActualLocalOperator432 X o U t R hR ord d Z hZ w,
    twist_scalar,actualPortPhysicalPreCARWordGauge432]

theorem actualPortEmuDressedOriginalInRegion432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    YM.CF.Fixed.InRegion (actualPortPhysicalWordReadFinset432 w) (actualPortPhysicalWordParity432 w)
      (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w):=by
  refine ⟨actualPortEmuDressedPhysicalContinuous432 X o t R hR ord d Z hZ w,?_,
    fun U=>actualPortEmuDressedOriginalMatterSupport432 X o U t R hR ord d Z hZ w,
    fun g U=>actualPortEmuDressedPhysicalWordGauge432 X o U g t R hR ord d Z hZ w⟩
  rw [←actualPortPhysicalWordReadRegionFinset432]
  exact actualPortEmuDressedPhysicalLocality432 X o t R hR ord d Z hZ w
end
end Paper
#print axioms Paper.actualPortPhysicalPreCARWordGauge432
#print axioms Paper.actualPortEmuDressedPhysicalWordGauge432
#print axioms Paper.actualPortEmuDressedOriginalInRegion432
