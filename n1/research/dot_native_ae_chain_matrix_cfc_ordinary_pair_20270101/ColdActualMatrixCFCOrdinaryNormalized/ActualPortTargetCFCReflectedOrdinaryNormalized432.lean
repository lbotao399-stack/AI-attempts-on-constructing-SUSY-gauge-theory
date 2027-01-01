import ActualPortTargetCFCReflectedOrdinary432
/-! The actual signed-reflected CFC physical ratio has precisely the
same ordinary target empty denominator as the original unmarked law.
One fixed positive Wilson scalar cancels in totalized division;
the old source's exact paired reflection is retained. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortTargetCFCReflectedOrdinaryEmpty432(X:Sheen m B)
    (o:Site (CSide m B))(R β r:ℝ)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortTargetCFCReflectedOrdinary432 X o R β r i d Z [] []=
      actualPortTargetCFCMarkedIntegral432 β r d Z []:=by
  unfold actualPortTargetCFCReflectedOrdinary432 actualPortTargetCFCMarkedIntegral432
  simp [actualPortPhysicalReflectedPairScalar432,actualPortPhysicalReflectedPairRoster432,
    actualPortPhysicalReflectedLocalRoster432,actualPortPhysicalDirectLocalRoster432,
    actualPortEmuReaderScale432,actualPortPhysicalWordParity432,YM.CF.Reflect.chord,actualPortTargetWord432]

theorem actualPortTargetCFCReflectedOrdinaryNormalized432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432))
    (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
    (hpos:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<(CSide m B).val):
    actualPortTargetCFCReflectedOrdinary432 X o R β r i d Z w v /
      actualPortTargetCFCMarkedIntegral432 β r d Z []=
        star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
          (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)*
            actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v)):=by
  rw [←actualPortTargetCFCReflectedOrdinaryEmpty432 X o R β r i d Z,
    actualPortTargetCFCReflectedOrdinaryTransport432 P X o R β r hr hR i d Z w v,
    actualPortTargetCFCReflectedOrdinaryTransport432 P X o R β r hr hR i d Z [] []]
  rw [mul_div_mul_left _ _ (by exact_mod_cast Real.exp_ne_zero (β*(Fintype.card (YM.Lattice.Face (ZMod (More (CSide m B)).val)):ℝ)))]
  exact actualPortRootedReflectedOrdinaryNormalized432 P hp X o t R hR0 ord c b β r k l hc hB hr hrk ht ht2 T hT hR i d Z hZ w v hw hv hpos
end
end Paper
#print axioms Paper.actualPortTargetCFCReflectedOrdinaryEmpty432
#print axioms Paper.actualPortTargetCFCReflectedOrdinaryNormalized432
