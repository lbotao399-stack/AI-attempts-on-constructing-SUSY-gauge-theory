import ActualPortTargetMatrixCFC432
import ActualPortTargetMatrixMarkedIntegral432

/-! The exact ordinary CFC overlap, not a spectral-frame replacement,
appears in the matrix target marked law. The smooth cutoff gives
original Guard and actual physical Safe on its support. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

def actualPortTargetCFCMarkedIntegral432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (β r:ℝ)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫V:TargetNativeGaugeField (N*2),
    (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V:ℂ)*
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (C*actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 V))*
      actualPortTargetWord432 V Z w) ∂actualPortTargetGaugeMeasureLight432 (N*2)

theorem actualPortTargetNativeRealSafe432
    (P:Grasp Y B e)(U:Skin m B)(hU:Guard U e)
    (d:Site (CSide m B)):
    Safe (frame actualPortRealColorHom432 (links U) d).H:=by
  have h0:Safe (frame matter (links U) d).H:=
    band matter (links U) d (plaq_lens P.baseY hU)
  have hSym:Safe (frame actualPortSymmetricSquareHom432 (links U) d).H:=by
    rw [←actualPortMatterHermitianReindex432]
    exact actualIndexSafeReindex432 _ _ h0
  have hh:=actualPortColorChangeHermitian432 actualPortColorPauliUnitary432
    actualPortSymmetricSquareHom432 actualPortRealColorHom432 (fun g=>rfl) (links U) d
  rw [←hh]
  exact hSym.twisted (actualPortColorChange432 (CSide m B) actualPortColorPauliUnitary432)

theorem actualPortTargetCFCMarkedIntegralTransport432
    (P:Grasp Y B e)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (β r:ℝ)(hr:0<r)
    (hR:∀(N:Side)(U:Bkg N),(∀p:Face (ZMod N.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortTargetCFCMarkedIntegral432 β r d Z w=
      actualPortTargetMatrixMarkedIntegral432 β r d Z w:=by
  unfold actualPortTargetCFCMarkedIntegral432 actualPortTargetMatrixMarkedIntegral432
  dsimp only
  rw [actualPortGaugeIntegralTransport432,actualPortGaugeIntegralTransport432]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  dsimp only
  let M:=Domain m B
  by_cases hc:(∏p:Cell M,actualPaperNativeFaceCutoff432 r U p)=0
  · have hz:actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
        (actualPortNativeGaugeField432 U)=0:=by
      rw [actualPortNativeWilsonWeight432]
      change _*_* (∏p:Cell M,actualPaperNativeFaceCutoff432 r U p)=0
      rw [hc,mul_zero]
    rw [hz,Complex.ofReal_zero,zero_mul,zero_mul]
  · have hg:=actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hc
    have hs:Safe (frame actualPortTargetMatrixAdjointHom432
      (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).H:=by
      rw [actualPortTargetMatrixFineFrame432]
      exact actualPortTargetNativeRealSafe432 P U hg d
    rw [actualPortTargetMatrixCFC432 _ _ hs]

theorem actualPortTargetCFCMarkedNormalized432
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
    actualPortTargetCFCMarkedIntegral432 β r d Z w /
      actualPortTargetCFCMarkedIntegral432 β r d Z []=
      actualPortRootedMarkedIntegral432 P X c b β r d Z w /
        actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1):=by
  rw [actualPortTargetCFCMarkedIntegralTransport432 P β r hr hR d Z w,
    actualPortTargetCFCMarkedIntegralTransport432 P β r hr hR d Z []]
  exact actualPortTargetMatrixMarkedNormalized432 P k X c b β r h hB hr ht ht2 hR d Z hZ w hw
end
end Paper
#print axioms Paper.actualPortTargetNativeRealSafe432
#print axioms Paper.actualPortTargetCFCMarkedIntegralTransport432
#print axioms Paper.actualPortTargetCFCMarkedNormalized432
