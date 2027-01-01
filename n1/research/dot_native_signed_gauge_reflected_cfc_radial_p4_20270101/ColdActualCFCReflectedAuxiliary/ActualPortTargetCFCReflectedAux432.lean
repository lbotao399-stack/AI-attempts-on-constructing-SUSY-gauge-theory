import ActualPortRootedReflectedAuxNormalized432
import ActualPortTargetMatrixCFCMarked432
/-! Actual matrix-target CFC auxiliary reflected pair, with genuine
same physical doubled gauge measure and explicit inverse native gauge
equivalence for the signed old source. Arbitrary ordered whole words;
no ordinary contact replacement or fitted continuum comparison. -/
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

def actualPortTargetCFCReflectedAux432(X:Sheen m B)(o:Site (CSide m B))(R β r:ℝ)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  let N:=CSide m B
  ∫V:TargetNativeGaugeField (N*2),
    (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V:ℂ)*
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (actualPortAuxBlockKernel432 (spin N (Fin 3) actualPortTargetChargeLight432)
        (spin N (Fin 3) actualPortTargetChargeLight432*actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 V))) *
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3)))
          (ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
            (actualPortOriginalReflectedPhysicalPairPolynomial432 X o
              ((actualPortGaugeMeasurableEquiv432 (N*2)).symm V) R i d Z w v)))
    ∂actualPortTargetGaugeMeasureLight432 (N*2)

theorem actualPortTargetCFCReflectedAuxTransport432(P:Grasp Y B e)(X:Sheen m B)
    (o:Site (CSide m B))(R β r:ℝ)(hr:0<r)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortTargetCFCReflectedAux432 X o R β r i d Z w v=
      (Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod (More (CSide m B)).val)):ℝ)):ℂ)*
        actualPortRawReflectedAuxPairIntegral432 X o R β r i d Z w v:=by
  let N:=CSide m B
  unfold actualPortTargetCFCReflectedAux432 actualPortRawReflectedAuxPairIntegral432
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

theorem actualPortTargetCFCReflectedAuxNormalized432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortTargetCFCReflectedAux432 X o R β r i d Z w v /
      actualPortTargetCFCReflectedAux432 X o R β r i d Z [] []=
        star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
          (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)*
            actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v)):=by
  rw [actualPortTargetCFCReflectedAuxTransport432 P X o R β r hr hR i d Z w v,
    actualPortTargetCFCReflectedAuxTransport432 P X o R β r hr hR i d Z [] []]
  rw [mul_div_mul_left _ _ (by exact_mod_cast Real.exp_ne_zero (β*(Fintype.card (YM.Lattice.Face (ZMod (More (CSide m B)).val)):ℝ)))]
  exact actualPortRootedReflectedAuxNormalized432 P hp X o t R hR0 ord c b β r k l hc hB hr hrk ht ht2 T hT hR i d Z hZ w v

end
end Paper
#print axioms Paper.actualPortTargetCFCReflectedAuxTransport432
#print axioms Paper.actualPortTargetCFCReflectedAuxNormalized432
