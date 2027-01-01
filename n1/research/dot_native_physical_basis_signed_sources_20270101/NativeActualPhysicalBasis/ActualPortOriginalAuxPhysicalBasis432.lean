import ActualPortOriginalAuxPhysicalBasisCore432
import ActualPortAuxBlockReindexBerezin432
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
theorem actualPortOriginalAuxBasis432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    ∃κ:ℂ,κ≠0 ∧ ∀ (P:Grasp Y B e)(k:P.roundZ≤N.val)
      (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
      (O:actualPortGrass432 (Tx N (Fin 3)⊕Tx N (Fin 3))),
      actualPortMarkedNativeFiberPoly432 (Tset N)ᶜ (postC X) (spar j firstM U)
        (actualPortPhysicalToOriginalAux432 N O)=
        κ*actualPortBerezinLight432
          (actualPortGrassGaussian432 (actualPortAuxBlockKernel432
            (spin N (Fin 3) actualPortTargetChargeLight432)
            (spin N (Fin 3) actualPortTargetChargeLight432*
               (frame actualPortRealColorHom432 (links U) (northZ m B)).overlap))*O):=by
  dsimp only
  let N:=CSide m B
  let f:=actualPortPhysicalSingleEquiv432 N
  obtain ⟨κ,hκ,hre⟩:=actualPortAuxBlockBerezinReindex432 f
  refine ⟨κ,hκ,fun P k U hU X O=>?_⟩
  let R:=postC X*(tickA N-((1:Op (Single N))-tickA N))
  let Q:=R*(tickA N*spar j firstM U+((1:Op (Single N))-tickA N)*((1:Op (Single N))-spar j firstM U))
  let A0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
    (Cfield (hook X ∘ node)*spin N Slot grading)
  let B0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
    (Cfield (hook X ∘ node)*spin N Slot grading*(frame matter (links U) (northZ m B)).overlap)
  let V:=ExteriorAlgebra.map ((actualPortAuxBlockBasis432
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).val)ᵀ).toLin' O
  have hA:actualPortAuxOpReindex432 f A0=R:=actualPortOriginalChargeReindex432 X
  have hB:actualPortAuxOpReindex432 f B0=Q:=actualPortOriginalQuadraticReindex432 P k U hU X
  have hNative:=hre A0 B0 V
  rw [hA,hB] at hNative
  have h0:cutM (((Tset N)ᶜ)ᶜ)=tickA N:=by rw [compl_compl,←touchP]
  have hker:=actualPortMarkedNativeKernelBlock432 (postC X)
    (tickA N-((1:Op (Single N))-tickA N))
    (tickA N*spar j firstM U+((1:Op (Single N))-tickA N)*((1:Op (Single N))-spar j firstM U))
  have hSafe:Safe (frame matter (links U) (northZ m B)).H:=
    band matter (links U) (northZ m B) (plaq_lens P.baseY hU)
  have hColor:=actualPortAuxPhysicalColorBlock432 (links U) (northZ m B) (hook X ∘ node) hSafe O
  unfold actualPortMarkedNativeFiberPoly432
  dsimp only
  rw [h0,hker]
  change actualPortBerezinLight432
    (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 R Q)*
      actualPortExteriorReindex432 (f.sumCongr f) V)=_
  exact hNative.trans (congrArg (fun z:ℂ=>κ*z) hColor)

end
end Paper
#print axioms Paper.actualPortOriginalAuxBasis432
