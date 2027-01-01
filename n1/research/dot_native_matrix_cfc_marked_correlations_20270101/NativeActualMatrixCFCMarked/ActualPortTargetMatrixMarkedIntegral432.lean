import ActualPortTargetGaugeMeasurableEquiv432
import ActualPortTargetMatrixFrame432
import ActualPortRootedMarkedEmpty432

/-! Exact matrix defining-group marked finite target expectation on
the actual doubled physical Haar measure. Native word comparison is
reused only after the genuine two-link frame and measurable bijection
transport, with the same cutoff and normalization. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

def actualPortTargetMatrixMarkedIntegral432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (β r:ℝ)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫V:TargetNativeGaugeField (N*2),
    (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V:ℂ)*
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (C*(frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 V) d).overlap)*
      actualPortTargetWord432 V Z w) ∂actualPortTargetGaugeMeasureLight432 (N*2)

theorem actualPortTargetMatrixMarkedIntegralTransport432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (β r:ℝ)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortTargetMatrixMarkedIntegral432 β r d Z w=
      actualPortRawTargetMarkedIntegral432 β r d Z w:=by
  unfold actualPortTargetMatrixMarkedIntegral432 actualPortRawTargetMarkedIntegral432
  dsimp only
  rw [actualPortGaugeIntegralTransport432]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  dsimp only
  have h := actualPortTargetMatrixFineFrame432 (N:=CSide m B) U d
  rw [h]

theorem actualPortTargetMatrixMarkedNormalized432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup):
    actualPortTargetMatrixMarkedIntegral432 β r d Z w /
      actualPortTargetMatrixMarkedIntegral432 β r d Z []=
      actualPortRootedMarkedIntegral432 P X c b β r d Z w /
        actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1):=by
  rw [actualPortTargetMatrixMarkedIntegralTransport432 (B:=B) (m:=m) β r d Z w,
    actualPortTargetMatrixMarkedIntegralTransport432 (B:=B) (m:=m) β r d Z [],
    actualPortRootedMarkedNormalized432 P k X c b β r h hB hr ht ht2 hR d Z hZ w hw,
    actualPortRootedMarkedEmpty432]

end
end Paper
#print axioms Paper.actualPortTargetMatrixMarkedIntegralTransport432
#print axioms Paper.actualPortTargetMatrixMarkedNormalized432
