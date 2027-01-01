import ActualPortRootedReflectedOrdinaryNormalized432
import ActualPortTargetMatrixCFCMarked432
/-! The actual signed-reflected ordinary pair is transported to the
same matrix Haar target and literal CFC overlap. Its local signed
reflection is obtained by the exact measurable inverse gauge
equivalence (not a forward plaquette). One fixed Wilson constant
cancels from marked and empty normalized ratios. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortTargetCFCReflectedOrdinary432(X:Sheen m B)(o:Site (CSide m B))(R β r:ℝ)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  let N:=CSide m B
  ∫V:TargetNativeGaugeField (N*2),
    (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V:ℂ)*
      (actualPortPhysicalReflectedPairScalar432 (B:=B) (m:=m) o R d w v * actualPortBerezinLight432
        (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432*
          actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 V))*
          ((actualPortPhysicalReflectedPairRoster432 X ((actualPortGaugeMeasurableEquiv432 (N*2)).symm V) i d Z w v).map
            fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod))
      ∂actualPortTargetGaugeMeasureLight432 (N*2)

theorem actualPortTargetCFCReflectedOrdinaryTransport432(P:Grasp Y B e)(X:Sheen m B)
    (o:Site (CSide m B))(R β r:ℝ)(hr:0<r)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortTargetCFCReflectedOrdinary432 X o R β r i d Z w v=
      (Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod (More (CSide m B)).val)):ℝ)):ℂ)*
        actualPortRawReflectedOrdinaryPairIntegral432 X o R β r i d Z w v:=by
  let N:=CSide m B
  unfold actualPortTargetCFCReflectedOrdinary432 actualPortRawReflectedOrdinaryPairIntegral432
  dsimp only
  rw [actualPortGaugeIntegralTransport432,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  dsimp only
  have hu:(actualPortGaugeMeasurableEquiv432 (N*2)).symm (actualPortNativeGaugeField432 U)=U:=by
    rw [←actualPortGaugeMeasurableEquivApply432]
    exact MeasurableEquiv.symm_apply_apply _ U
  rw [hu]
  have hw:actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) (actualPortNativeGaugeField432 U)=
      Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod (More N).val)):ℝ))*
        (bare β U*∏p:Cell (More N),actualPaperNativeFaceCutoff432 r U p):=by
    rw [actualPortNativeWilsonWeight432]
    exact mul_assoc _ _ _
  rw [hw,Complex.ofReal_mul,mul_assoc]
  apply congrArg (fun z:ℂ=>(Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod (More N).val)):ℝ)):ℂ)*z)
  by_cases hc:(∏p:Cell (More N),actualPaperNativeFaceCutoff432 r U p)=0
  · have hz:bare β U*∏p:Cell (More N),actualPaperNativeFaceCutoff432 r U p=0:=by rw [hc,mul_zero]
    rw [hz,Complex.ofReal_zero,zero_mul,zero_mul]
  · have hg:=actualPortNativeGuardFromNonzeroCutoff432 r hr hR U hc
    have hs:Safe (frame actualPortTargetMatrixAdjointHom432
      (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).H:=by
      rw [actualPortTargetMatrixFineFrame432]
      exact actualPortTargetNativeRealSafe432 P U hg d
    rw [actualPortTargetMatrixCFC432 _ _ hs,actualPortTargetMatrixFineFrame432]

end
end Paper
#print axioms Paper.actualPortTargetCFCReflectedOrdinaryTransport432
