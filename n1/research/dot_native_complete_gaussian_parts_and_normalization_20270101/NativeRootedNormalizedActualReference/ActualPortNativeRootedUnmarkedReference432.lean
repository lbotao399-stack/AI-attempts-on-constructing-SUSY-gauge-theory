import ActualPortNativeRootedUnmarkedNormalized432
import ActualPortTargetReferenceNonzero432

/-! Same finite normalized actual rooted law with the literal physical
reference now supplied, using exact skew-unitary Berezin nonvanishing.
No interacting partition nonvanishing input is used for equality of
the totalized normalized expressions. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortRootedUnmarkedNormalizedReference432
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(F:Skin m B→ℂ):
    actualPortRawTargetUnmarkedIntegral432 β r d F /
      actualPortRawTargetUnmarkedIntegral432 β r d (fun _=>1)=
    actualPortRootedUnmarkedIntegral432 P c b β r F /
      actualPortRootedUnmarkedIntegral432 (m:=m) P c b β r (fun _=>1):=
  actualPortRootedUnmarkedNormalized432 P k X
    (actualPortTargetReferenceNonzero432 (CSide m B)) c b β r h hB hr ht ht2 hR d F
end
end Paper
#print axioms Paper.actualPortRootedUnmarkedNormalizedReference432
