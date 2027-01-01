import ActualPortRootedEmuDressedOriginalNumeratorFineRebind432
import ActualPaperNativeRootedPartition432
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

theorem actualPortRootedDressedOriginalEval432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup):
    actualPortEmuReaderScale432 o R w *
      (actualPortRawTargetMarkedIntegral432 (B:=B) (m:=m) β r d Z w /
        actualPortRawTargetMarkedIntegral432 (B:=B) (m:=m) β r d Z [])=
      star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
        (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)):=by
  rw [actualPortRootedEmuDressedNormalized432 P hp X o t R hR0 ord c b β r hc hB hr ht ht2 hR d Z hZ w hw]
  unfold YM.CF.Fixed.evalNormalized
  rw [star_div₀,actualPortRootedDressedOriginalNumerator432 P hp X o t R ord c b β r k l hc hB hr hrk ht ht2 T hT d Z w,
    actualPaperNativeRootedPartition432 P hp c b β r k l hc hB hr hrk ht ht2 T hT]
end
end Paper
#print axioms Paper.actualPortRootedDressedOriginalEval432
