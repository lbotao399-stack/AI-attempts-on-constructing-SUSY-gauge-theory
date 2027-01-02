import ActualPortTargetProperShapeGaussian432
import ActualPortTargetProperShapeMassless432
import ActualPortTargetProperShapeGaugeIntegral432
import ActualPortTargetMatrixCFCMarked432
/-! Literal arbitrary marked whole target finite law covariance
under the SAME physical proper shape transformation, for ordinary
CFC and heat auxiliary. Shape spin/charge/Berezin and actual target
Haar/Wilson scalar are exact; source label covariance and fitted
birth and test shift are separate. -/
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.WilsonStartup YM.Ac YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.CF.Dial YM.CF.Brace YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

def actualPortTargetShapeMarked432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (F:TargetNativeGaugeField (N*2)→actualPortGrass432 (Tx N (Fin 3)))
    (V:TargetNativeGaugeField (N*2)):actualPortGrass432 (Tx N (Fin 3)):=
  ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
    (F (actualPortTargetProperShapeGauge432 N a V))

def actualPortTargetAuxWholeIntegral432 (β r u m:ℝ)(d:Site N)
    (F:TargetNativeGaugeField (N*2)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  ∫V,(actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V*
    actualPortTargetAuxHeatWeight432 d u V:ℝ) • actualPortBerezinLight432
      (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432*
        actualPortTargetAuxHeatOperator432 d u m V)*F V) ∂actualPortTargetGaugeMeasureLight432 (N*2)

def actualPortTargetOrdinaryWholeIntegral432 (β r:ℝ)(d:Site N)
    (F:TargetNativeGaugeField (N*2)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  ∫V,(actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V:ℝ) • actualPortBerezinLight432
      (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432*
        actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 V))*F V) ∂actualPortTargetGaugeMeasureLight432 (N*2)

theorem actualPortTargetShapeAuxWhole432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(β r u m:ℝ)(d:Site N)
    (F:TargetNativeGaugeField (N*2)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortTargetAuxWholeIntegral432 β r u m d (actualPortTargetShapeMarked432 a S d F)=
      actualPortTargetAuxWholeIntegral432 β r u m d F:=by
  unfold actualPortTargetAuxWholeIntegral432
  conv_rhs => rw [←actualPortTargetShapeGaugeIntegral432 N a _]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro V
  obtain ⟨U,rfl⟩:∃U:Bkg (More N),actualPortNativeGaugeField432 U=V:=
    ⟨(actualPortGaugeMeasurableEquiv432 (N*2)).symm V,(actualPortGaugeMeasurableEquiv432 (N*2)).apply_symm_apply V⟩
  unfold actualPortTargetShapeMarked432
  dsimp only
  rw [actualPortTargetShapeGaugeNative432,actualPortTargetShapeWilsonWeight432,
    ←actualPortTargetShapeAuxHeatWeight432 a S h U d u,
    ←actualPortTargetShapeAuxHeatOperator432 a S h U d u m]
  rw [actualPortTargetShapeGaussianMarked432 a S h d]

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]

theorem actualPortTargetShapeOrdinaryWhole432(P:Grasp Y B e)
    (a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(β r:ℝ)(hr:0<r)
    (hR:∀(K:Side)(U:Bkg K),(∀p:Face (ZMod K.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))
    (F:TargetNativeGaugeField (CSide m B*2)→actualPortGrass432 (Tx (CSide m B) (Fin 3))):
    actualPortTargetOrdinaryWholeIntegral432 β r d (actualPortTargetShapeMarked432 a S d F)=
      actualPortTargetOrdinaryWholeIntegral432 β r d F:=by
  unfold actualPortTargetOrdinaryWholeIntegral432
  conv_rhs => rw [←actualPortTargetShapeGaugeIntegral432 (CSide m B) a _]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro V
  obtain ⟨U,rfl⟩:∃U:Skin m B,actualPortNativeGaugeField432 U=V:=
    ⟨(actualPortGaugeMeasurableEquiv432 (CSide m B*2)).symm V,(actualPortGaugeMeasurableEquiv432 (CSide m B*2)).apply_symm_apply V⟩
  unfold actualPortTargetShapeMarked432
  dsimp only
  rw [actualPortTargetShapeGaugeNative432,actualPortTargetShapeWilsonWeight432]
  by_cases hc:(∏p:Cell (Domain m B),actualPaperNativeFaceCutoff432 r U p)=0
  · have hz:actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) (actualPortNativeGaugeField432 U)=0:=by
      rw [actualPortNativeWilsonWeight432]
      change _*_* (∏p:Cell (Domain m B),actualPaperNativeFaceCutoff432 r U p)=0
      rw [hc,mul_zero]
    rw [hz,zero_smul,zero_smul]
  · have hG:=actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hc
    have hs:Safe (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)):=by
      unfold actualPortTargetFineH432
      rw [actualPortTargetMatrixFineFrame432]
      exact actualPortTargetNativeRealSafe432 P U hG d
    rw [←actualPortTargetShapeMassless432 a S h U d hs,actualPortTargetShapeGaussianMarked432 a S h d]
end
end Paper
#print axioms Paper.actualPortTargetShapeAuxWhole432
#print axioms Paper.actualPortTargetShapeOrdinaryWhole432
