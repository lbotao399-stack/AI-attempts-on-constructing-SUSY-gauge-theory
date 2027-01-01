import ActualPortEmuReflectedOriginalSigmaWord432
import ActualPortOriginalPhysicalSigmaInverse432
/-! Literal reflected old FC operator product has an explicit physical
sigma polynomial via the inverse of the true original Majorana change
of basis. The exact original marked Berezin identity applies to this
whole polynomial (not the product of expectations). Native stored AP
cut and signed reflected paths are retained. No ordinary-lambda
contact replacement or continuum reflection comparison is asserted. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators InnerProductSpace Matrix
noncomputable section
set_option maxHeartbeats 1400000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortOriginalReflectedPhysicalPairPolynomial432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)
    (R:ℝ)(i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):actualPortGrass432 (Tx (CSide m B) (Fin 3)):=
    actualPortOriginalToPhysicalSigma432 (CSide m B)
      (actualPortEmuReflectedOriginalSigmaWord432 X o U R i d Z w * actualPortEmuDirectOriginalSigmaWord432 X o U R d Z v)

theorem actualPortOriginalReflectedPhysicalPairRead432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)
    (t:E)(R:ℝ)(hR:0≤R)(ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (i:Axis)(d:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortOriginalAntiReader432 X (actualPortPhysicalToOriginalSigma432 (CSide m B)
      (actualPortOriginalReflectedPhysicalPairPolynomial432 X o U R i d Z w v))=
      YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U *
      actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v U:=by
  unfold actualPortOriginalReflectedPhysicalPairPolynomial432
  rw [actualPortOriginalPhysicalSigmaInverse432]
  exact actualPortEmuReflectedPairOriginalSigmaEval432 X o U t R hR ord i d Z hZ w v

theorem actualPortOriginalReflectedPhysicalPairFiber432:
    let N:=CSide m B
    ∃κ:ℂ,κ≠0 ∧ ∀ (P:Grasp Y B e)(k:P.roundZ≤N.val)(U:Skin m B)(hU:Guard U e)(X:Sheen m B)
      (o:Site N)(t:E)(R:ℝ)(hR:0≤R)(ord:Site N×ActualPortFieldLight432→Lattice.Order)
      (i:Axis)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
      (w v:List (Site N×ActualPortFieldLight432)),
      κ*actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxBlockKernel432 (spin N (Fin 3) actualPortTargetChargeLight432)
          (spin N (Fin 3) actualPortTargetChargeLight432*(frame actualPortRealColorHom432 (links U) (northZ m B)).overlap)) *
        ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3)))
          (actualPortOriginalReflectedPhysicalPairPolynomial432 X o U R i d Z w v))=
      actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) [] *
        star (inner ℂ (mateK N)
          (acts (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U *
              actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v U) (changeM P U firstM))):=by
  dsimp only
  obtain ⟨κ,hκ,h⟩:=actualPortOriginalPhysicalMarkedPolynomial432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  refine ⟨κ,hκ,fun P k U hU X o t R hR ord i d Z hZ w v=>?_⟩
  let O:=actualPortOriginalReflectedPhysicalPairPolynomial432 X o U R i d Z w v
  have hf:=h P k U hU X O
  have hr:=actualPortOriginalReflectedPhysicalPairRead432 X o U t R hR ord i d Z hZ w v
  unfold actualPortOriginalAntiReader432 at hr
  rw [hr] at hf
  exact hf
end
end Paper
#print axioms Paper.actualPortOriginalReflectedPhysicalPairRead432
#print axioms Paper.actualPortOriginalReflectedPhysicalPairFiber432
