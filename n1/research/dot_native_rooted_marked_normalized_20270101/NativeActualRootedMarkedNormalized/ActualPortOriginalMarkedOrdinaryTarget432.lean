import ActualPortOriginalAuxPhysicalPolynomial432
import ActualPortPhysicalPreSigmaWord432
import ActualPortAuxBlockSecondIntegral432
import ActualPortSeamTargetWholeMarked432

/-! Whole finite marked physical target word and actual original Elys
native CAR reader. Both fixed orientation factors are retained before
any normalization, and the AP cut move inserts exactly the existing
parity/word sign. The physical fine gauge field is the same raw Skin. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalMarkedOrdinaryTarget432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    ∃K:ℂ,K≠0 ∧ ∀ (P:Grasp Y B e)(k:P.roundZ≤N.val)(U:Skin m B)(hU:Guard U e)(X:Sheen m B)
      (d:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
      (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
      (w:List (Site N×ActualPortFieldLight432))(hw:(w.map Prod.fst).Nodup),
      K*((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod*
        actualPortBerezinLight432
          (actualPortGrassGaussian432 (spin N (Fin 3) actualPortTargetChargeLight432*
            (frame actualPortRealColorHom432 (links U) d).overlap)*actualPortTargetWord432 (actualPortNativeGaugeField432 U) Z w))=
      actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) [] *
      star (inner ℂ (mateK N) (acts (cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
          (actualPortOriginalMarkedRightSupport432 X)
          (actualPortPhysicalToOriginalSigma432 N (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w))))
            (changeM P U firstM))):=by
  dsimp only
  let N:=CSide m B
  obtain ⟨κ,hκ,hK⟩:=actualPortOriginalPhysicalMarkedPolynomial432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  obtain ⟨ρ,hρ,hR⟩:=actualPortAuxPhysicalOrdinarySeparated432 (N:=N)
  refine ⟨κ*ρ,mul_ne_zero hκ hρ,fun P k U hU X d Z hZ w hw=>?_⟩
  let V:=actualPortNativeGaugeField432 U
  let A:=spin N (Fin 3) actualPortTargetChargeLight432
  let C:=A*(frame actualPortRealColorHom432 (links U) (northZ m B)).overlap
  have hM:=hK P k U hU X (actualPortPhysicalPreSigmaWord432 V Z w)
  rw [actualPortPhysicalPreSigmaWordEmb432] at hM
  have hker:actualPortAuxBlockKernel432 A C=actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) C:=rfl
  change κ*actualPortBerezinLight432
    (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A C)*actualPortAuxPreWord432 V Z w)=_ at hM
  rw [hker,hR C V Z w hw] at hM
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
  rw [actualPortSeamTargetWholeMarkedBerezin432 actualPortRealColorHom432 (links U) V
    actualPortTargetChargeLight432 Z hZ d w hReal]
  rw [mul_assoc]
  exact hM
end
end Paper
#print axioms Paper.actualPortOriginalMarkedOrdinaryTarget432
