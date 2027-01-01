import ActualPortTargetCFCReflectedAux432
import ActualPortPhysicalAuxEmptyFactor432
import ActualPortReflectedEmptyPolynomial432
/-! The target CFC whole reflected auxiliary ratio uses exactly the
same ordinary unmarked target denominator up to the one fixed nonzero
auxiliary block orientation. Empty polynomial is literally one.
No interacting partition nonzero or marked ordinary replacement. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Scree YM.CF.Skye Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 750000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortTargetCFCReflectedAuxEmpty432:
    let N:=CSide m B
    ∃ρ:ℂ,ρ≠0 ∧ ∀(X:Sheen m B)(o:Site N)(R β r:ℝ)(i:Axis)(d:Site N)
       (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ),
       actualPortTargetCFCReflectedAux432 X o R β r i d Z [] []=
         ρ*actualPortTargetCFCMarkedIntegral432 β r d Z []:=by
  dsimp only
  let N:=CSide m B
  obtain ⟨ρ,hρ,h⟩:=actualPortPhysicalAuxEmptyFactor432 (N:=N)
  refine ⟨ρ,hρ,fun X o R β r i d Z=>?_⟩
  unfold actualPortTargetCFCReflectedAux432 actualPortTargetCFCMarkedIntegral432
  dsimp only
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro V
  dsimp only
  have hem:=actualPortOriginalReflectedPhysicalPairEmpty432 X o
    ((actualPortGaugeMeasurableEquiv432 (N*2)).symm V) R i d Z
  rw [hem,map_one,map_one,mul_one]
  let A:=spin N (Fin 3) actualPortTargetChargeLight432
  let Q:=A*actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 V)
  have hA:A=actualPortAuxPhysicalCharge432 N:=rfl
  have hB:actualPortTargetWord432 V Z []=1:=rfl
  rw [hB,mul_one]
  change _ * actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A Q))=
      ρ*(_*actualPortBerezinLight432 (actualPortGrassGaussian432 Q))
  have hker:actualPortAuxBlockKernel432 A Q=actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) Q:=rfl
  rw [hker,h Q,mul_left_comm]

theorem actualPortTargetCFCReflectedAuxOrdinaryDenominator432
    {L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
    (P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(t:E)(R:ℝ)(hR0:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)(hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)
    (ht:b.threshold^2≤r^2/2)(ht2:b.threshold^2<2)(T:Loom (CSide m B))(hT:Roof (CSide m B) k e l T)
    (hR:∀(n:Side)(U:Bkg n),(∀p:Face (ZMod n.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0):
    ∃ρ:ℂ,ρ≠0 ∧ ∀ w v:List (Site (CSide m B)×ActualPortFieldLight432),
      actualPortTargetCFCReflectedAux432 X o R β r i d Z w v /
        (ρ*actualPortTargetCFCMarkedIntegral432 β r d Z [])=
        star (YM.CF.Fixed.evalNormalized P (actualPaperNativeRootedLaunch432 c b β r (CSide m B)) T
          (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)*
            actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v)):=by
  obtain ⟨ρ,hρ,h⟩:=actualPortTargetCFCReflectedAuxEmpty432 (B:=B) (m:=m)
  refine ⟨ρ,hρ,fun w v=>?_⟩
  rw [←h X o R β r i d Z]
  exact actualPortTargetCFCReflectedAuxNormalized432 P hp X o t R hR0 ord c b β r k l hc hB hr hrk ht ht2 T hT hR i d Z hZ w v
end
end Paper
#print axioms Paper.actualPortTargetCFCReflectedAuxEmpty432
#print axioms Paper.actualPortTargetCFCReflectedAuxOrdinaryDenominator432
