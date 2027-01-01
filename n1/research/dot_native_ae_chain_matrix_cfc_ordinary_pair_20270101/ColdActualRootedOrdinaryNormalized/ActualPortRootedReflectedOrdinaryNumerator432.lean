import ActualPortWeightedFiberRebind432
import ActualPortRootedArbitraryOriginalNumerator432
import ActualPortOriginalReflectedPhysicalOrdinary432
/-! Exact finite integrated signed-reflected whole-word ordinary physical
Berezin numerator with the actual local charge contact on the same raw gauge Haar measure, smooth Wilson
weight and actual old rooted launch. The same fixed fibre orientation
is kept outside the integral; the actual Guard is derived on nonzero
cutoff support. No independent measure, denominator positivity or
continuum limit is inferred. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortRawReflectedOrdinaryPairIntegral432(X:Sheen m B)(o:Site (CSide m B))(R β r:ℝ)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  ∫ U:Skin m B, (bare β U * ∏p:Cell (More (CSide m B)),actualPaperNativeFaceCutoff432 r U p:ℝ) *
    (actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v * actualPortBerezinLight432
      (actualPortGrassGaussian432 (spin (CSide m B) (Fin 3) actualPortTargetChargeLight432*
        (frame actualPortRealColorHom432 (links U) d).overlap)*
          ((actualPortPhysicalReflectedPairRoster432 X U i d Z w v).map
            fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod))
      ∂YM.Wilson.prior SU.group (More (CSide m B))

theorem actualPortRootedReflectedOrdinaryNumerator432:
    let N:=CSide m B
    ∃κ:ℂ,κ≠0 ∧ ∀(P:Grasp Y B e)(hp:P.roundZ≤N.val)(X:Sheen m B)
      (o:Site N)(t:E)(R:ℝ)(hR0:0≤R)(ord:Site N×ActualPortFieldLight432→Lattice.Order)
      (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
      (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom N)(hT:Roof N k e l T)
      (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
      (i:Axis)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
      (w v:List (Site N×ActualPortFieldLight432))
      (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
      (hpos:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<N.val),
      κ*actualPortRawReflectedOrdinaryPairIntegral432 X o R β r i d Z w v=
      actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) [] *
        star (YM.CF.Fixed.numerator P (actualPaperNativeRootedLaunch432 c b β r N) T
          (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) *
            actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v)):=by
  dsimp only
  let N:=CSide m B
  obtain ⟨κ,hκ,h⟩:=actualPortOriginalReflectedPhysicalOrdinary432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  refine ⟨κ,hκ,fun P hp X o t R hR0 ord c b β r k l hc hB hr hrk ht ht2 T hT hR i d Z hZ w v hw hv hpos=>?_⟩
  rw [actualPortRootedArbitraryOriginalNumerator432 P hp c b β r k l hc hB hr hrk ht ht2 T hT]
  unfold actualPortRawReflectedOrdinaryPairIntegral432 actualPortRootedArbitraryOriginalBeamIntegral432
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  have hn:1<(More N).val:=by
    change 1<N.val*2
    exact (show (1:ℕ)<2 by decide).trans_le (Nat.mul_le_mul_right 2 (Nat.one_le_of_lt N.property))
  filter_upwards [actualPortNativeRootedGaugeWeightAE432 hn c b β r hc hB hr ht ht2] with U hU
  change actualPortNativeRootedGaugeWeight432 c b β r U=bare β U*∏p:Cell (More N),actualPaperNativeFaceCutoff432 r U p at hU
  rw [hU]
  apply actualPortWeightedFiberRebind432
  intro hcut
  rw [←mul_assoc]
  exact h P hp U (actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hcut) X o t R hR0 ord i d Z hZ w v hw hv hpos
end
end Paper
#print axioms Paper.actualPortRootedReflectedOrdinaryNumerator432
