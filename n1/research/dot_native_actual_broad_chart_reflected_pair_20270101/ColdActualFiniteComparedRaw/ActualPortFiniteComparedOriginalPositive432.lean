import ActualPortRootedEmuDressedPhysicalScaleEvalFineRebind432
import ActualPortRootedDressedOriginalRootedRatioFineRebind432
import ActualPortEmuDressedOriginalPositive432
/-! Coimport-safe finite marked transfer of the exact same original
positive local test into the literal raw target ratio. At separated
sites the physical target and old rooted normalized word agree up to the
prescribed inverse-spacing field scale, and the very same old test is
eligible for the authentic Fixed.PositiveTest. No reflected word
identification, positivity of the interacting denominator, fixed-t
limit, or continuum comparison is asserted. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortFiniteComparedOriginalPositiveRaw432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(a:ℝ)(ha:0<a)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup)
    (i:Axis)(hpos:∀ x∈w,0<((node x.1) i).val∧((node x.1) i).val+2<(CSide m B).val)
    (heven:actualPortPhysicalWordParity432 w=false):
    let F:=actualPortEmuDressedEvaluatedTest432 X o t a⁻¹ ord d Z w
    YM.CF.Fixed.PositiveTest i F ∧
    (w.map fun x=>actualPortEmuPhysicalScaleFactor432 a x.2).prod *
      (actualPortRawTargetMarkedIntegral432 (B:=B) (m:=m) β r d Z w /
        actualPortRawTargetMarkedIntegral432 (B:=B) (m:=m) β r d Z [])=
      star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T F):=by
  intro F
  exact ⟨actualPortEmuDressedOriginalPositive432 X o t a⁻¹ (inv_nonneg.mpr ha.le) ord d Z hZ w i hpos heven,
    actualPortRootedDressedOriginalPhysicalScaleEval432 P hp X o t a ha ord c b β r k l hc hB hr hrk ht ht2 T hT hR d Z hZ w hw⟩

theorem actualPortFiniteComparedOriginalWholeRooted432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(a:ℝ)(ha:0<a)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    let F:=actualPortEmuDressedEvaluatedTest432 X o t a⁻¹ ord d Z w
    YM.CF.Fixed.InRegion (actualPortPhysicalWordReadFinset432 w) (actualPortPhysicalWordParity432 w) F ∧
    (w.map fun x=>actualPortEmuPhysicalScaleFactor432 a x.2).prod *
      (actualPortRootedMarkedIntegral432 P X c b β r d Z w /
        actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1))=
      star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T F):=by
  intro F
  exact ⟨actualPortEmuDressedOriginalInRegion432 X o t a⁻¹ (inv_nonneg.mpr ha.le) ord d Z hZ w,
    actualPortRootedDressedOriginalRootedRatio432 P hp X o t a ha ord c b β r k l hc hB hr hrk ht ht2 T hT hR d Z hZ w⟩
end
end Paper
#print axioms Paper.actualPortFiniteComparedOriginalPositiveRaw432
#print axioms Paper.actualPortFiniteComparedOriginalWholeRooted432
