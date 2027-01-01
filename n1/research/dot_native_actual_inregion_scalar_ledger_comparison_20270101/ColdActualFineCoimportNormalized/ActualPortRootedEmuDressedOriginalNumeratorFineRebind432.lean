import ActualPortEmuDressedEvaluatedTest432
import ActualPortRootedEmuDressedIntegral432
import ActualPortFixedEvalOriginalPrefixFineRebind432
import ActualPaperNativeRootedDenZIndependent432
import ActualPaperNativeOrbitBoundary432
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Exact original Fixed numerator/evalNormalized receiver for the
actual rooted launch. The coefficient-weighted Fock test remains a
function of the same raw U. Conjugation is the actual reader convention;
no denominator nonzero or continuum convergence is inferred. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortRootedDressedOriginalNumerator432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site (CSide m B)×ActualPortFieldLight432)):
    star (YM.CF.Fixed.numerator P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
      (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w))=
      actualPortRootedEmuDressedIntegral432 P X o t R ord c b β r d Z w:=by
  let G:=actualPaperNativeRootedLaunch432 c b β r (CSide m B)
  let O:=actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w
  let F:Pane (CSide m B)→ℂ:=fun U=>(bare β U*∏p:Cell (More (CSide m B)),actualPaperNativeFaceCutoff432 r U p:ℝ)*
    inner ℂ (mateK (CSide m B)) (acts (O U) (changeM P U firstM))
  have hV:(fun V:Orbit (CSide m B)=>beamZ (CSide m B) (acts (O V.1) (denZ G P T V)))=ᵐ[city (CSide m B)] fun V=>F V.1:=by
    filter_upwards [actualPaperNativeOrbitBoundary432 (CSide m B) b.threshold ht2] with V hEq
    change inner ℂ (mateK (CSide m B)) (acts (O V.1) (denZ G P T V))=F V.1
    rw [actualPaperNativeRootedDenZ432 P hp c b β r k l hc hB hr hrk ht T hT V hEq]
    unfold F
    rw [←Complex.coe_smul,map_smul,inner_smul_right]
  change star (∫V:Orbit (CSide m B),beamZ (CSide m B) (acts (O V.1) (denZ G P T V)) ∂city (CSide m B))=_
  rw [integral_congr_ae hV]
  have hpull:(∫V:Orbit (CSide m B),F V.1 ∂city (CSide m B))=∫U:Pane (CSide m B),F U ∂YM.Wilson.prior SU.group (More (CSide m B)):=by
    change (∫V:Orbit (CSide m B),F V.1 ∂(YM.Wilson.prior SU.group (More (CSide m B))).prod (depot (CSide m B)))=_
    rw [show (fun V:Orbit (CSide m B)=>F V.1)=(fun V:Orbit (CSide m B)=>F V.1*(1:ℂ)) from by funext V;simp,
      integral_prod_mul F (fun _ : Ids (CSide m B)=> (1:ℂ))]
    simp [integral_const,probReal_univ]
  rw [hpull]
  change conj (∫U:Pane (CSide m B),F U ∂YM.Wilson.prior SU.group (More (CSide m B)))=_
  rw [←integral_conj]
  unfold actualPortRootedEmuDressedIntegral432
  apply integral_congr_ae
  have hn:1<(More (CSide m B)).val:=by
    change 1<(CSide m B).val*2
    exact (show (1:ℕ)<2 by decide).trans_le (Nat.mul_le_mul_right 2 (Nat.one_le_of_lt (CSide m B).property))
  filter_upwards [actualPortNativeRootedGaugeWeightAE432 hn c b β r hc hB hr ht ht2] with U hU
  unfold F
  rw [map_mul,Complex.conj_ofReal,←hU]
  change _ * star (inner ℂ (mateK (CSide m B)) (acts (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U) (changeM P U firstM)))=_
  rw [actualPortEmuDressedEvaluatedTestBeam432]
  rfl

end
end Paper
#print axioms Paper.actualPortRootedDressedOriginalNumerator432
