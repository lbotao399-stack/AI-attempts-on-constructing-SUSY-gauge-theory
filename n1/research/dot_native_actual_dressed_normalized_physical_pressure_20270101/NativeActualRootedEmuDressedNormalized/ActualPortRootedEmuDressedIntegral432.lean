import ActualPortRootedEmuDressedReader432
/-! Exact finite integral replacement of the actual original native
physical reader by its literal weighted Emu.matchF word sum. The
coefficients remain inside the same raw rooted gauge integral and the
same AP seam factor. The source scale depends only on target labels
and R, not U; the denominator remains the original unmarked integral.
No continuum convergence or independent weighted-word analytic
estimate is asserted. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortRootedEmuDressedIntegral432(P:Grasp Y B e)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  ∫U:Skin m B,(actualPortNativeRootedGaugeWeight432 c b β r U:ℂ)*
    ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod *
      actualPortEmuReaderTermSum432 P X o U t R ord Z w)
      ∂YM.Wilson.prior SU.group (Domain m B)

theorem actualPortRootedEmuDressedIntegralScale432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuReaderScale432 o R w * actualPortRootedMarkedIntegral432 P X c b β r d Z w=
      actualPortRootedEmuDressedIntegral432 P X o t R ord c b β r d Z w:=by
  unfold actualPortRootedMarkedIntegral432 actualPortRootedEmuDressedIntegral432
  rw [←integral_const_mul]
  apply integral_congr_ae
  let N:=CSide m B
  let M:=Domain m B
  have hn:1<M.val:=by
    change 1<N.val*2
    exact (show 1<2 by decide).trans_le (Nat.mul_le_mul_right 2 (Nat.one_le_of_lt N.property))
  filter_upwards [actualPortNativeRootedGaugeWeightAE432 hn c b β r h hB hr ht ht2] with U hU
  change actualPortNativeRootedGaugeWeight432 c b β r U=bare β U*∏p:Cell M,actualPaperNativeFaceCutoff432 r U p at hU
  by_cases hc:(∏p:Cell M,actualPaperNativeFaceCutoff432 r U p)=0
  · simp [hU,hc]
  · have hg:=actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hc
    have hsource:=actualPortOriginalPhysicalReaderDressed432 P k X o U hg t R hR0 ord Z hZ w
    rw [←hsource]
    ring

theorem actualPortRootedEmuDressedNormalized432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup):
    actualPortEmuReaderScale432 o R w *
      (actualPortRawTargetMarkedIntegral432 β r d Z w /
        actualPortRawTargetMarkedIntegral432 (B:=B) (m:=m) β r d Z [])=
      actualPortRootedEmuDressedIntegral432 P X o t R ord c b β r d Z w /
        actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1):=by
  rw [actualPortRootedMarkedNormalized432 P k X c b β r h hB hr ht ht2 hR d Z hZ w hw,
    ←mul_div_assoc,
    actualPortRootedEmuDressedIntegralScale432 P k X o t R hR0 ord c b β r h hB hr ht ht2 hR d Z hZ w,
    actualPortRootedMarkedEmpty432]
end
end Paper
#print axioms Paper.actualPortRootedEmuDressedIntegralScale432
#print axioms Paper.actualPortRootedEmuDressedNormalized432
