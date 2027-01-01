import ActualPortOriginalReflectedPhysicalPairFiber432
import ActualPortAuxPhysicalSeamPolynomial432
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

theorem actualPortOriginalReflectedPhysicalPairCutFiber432:
    let N:=CSide m B
    ∃κ:ℂ,κ≠0 ∧ ∀ (P:Grasp Y B e)(k:P.roundZ≤N.val)(U:Skin m B)(hU:Guard U e)(X:Sheen m B)
      (o:Site N)(t:E)(R:ℝ)(hR:0≤R)(ord:Site N×ActualPortFieldLight432→Lattice.Order)
      (i:Axis)(d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
      (w v:List (Site N×ActualPortFieldLight432)),
      κ*actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxBlockKernel432 (spin N (Fin 3) actualPortTargetChargeLight432)
          (spin N (Fin 3) actualPortTargetChargeLight432*(frame actualPortRealColorHom432 (links U) d).overlap)) *
        ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3)))
          (ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
            (actualPortOriginalReflectedPhysicalPairPolynomial432 X o U R i d Z w v)))=
      actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) [] *
        star (inner ℂ (mateK N)
          (acts (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w)
            (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w) U *
              actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v U) (changeM P U firstM))):=by
  dsimp only
  obtain ⟨κ,hκ,h⟩:=actualPortOriginalReflectedPhysicalPairFiber432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  refine ⟨κ,hκ,fun P k U hU X o t R hR ord i d Z hZ w v=>?_⟩
  let N:=CSide m B
  have hs:Safe (frame matter (links U) (northZ m B)).H:=
    band matter (links U) (northZ m B) (plaq_lens P.baseY hU)
  have hReal:Safe (frame actualPortRealColorHom432 (links U) (northZ m B)).H:=by
    have hSym:Safe (frame actualPortSymmetricSquareHom432 (links U) (northZ m B)).H:=by
      rw [←actualPortMatterHermitianReindex432]
      exact actualIndexSafeReindex432 _ _ hs
    have hh:=actualPortColorChangeHermitian432 actualPortColorPauliUnitary432
      actualPortSymmetricSquareHom432 actualPortRealColorHom432 (fun g=>rfl) (links U) (northZ m B)
    rw [←hh]
    exact hSym.twisted (actualPortColorChange432 N actualPortColorPauliUnitary432)
  rw [actualPortAuxPhysicalSeamSigma432 d actualPortRealColorHom432 (links U) actualPortTargetChargeLight432 hReal]
  exact h P k U hU X o t R hR ord i d Z hZ w v

end
end Paper
#print axioms Paper.actualPortOriginalReflectedPhysicalPairCutFiber432
