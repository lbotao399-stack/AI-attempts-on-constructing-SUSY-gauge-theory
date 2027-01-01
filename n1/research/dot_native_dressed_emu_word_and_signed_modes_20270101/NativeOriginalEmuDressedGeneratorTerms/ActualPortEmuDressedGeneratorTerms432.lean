import ActualPortEmuPrefixWordPolynomial432
import ActualPortOriginalDressedTargetGenerator432
import ActualPortMarkedPolynomialSpan432
/-! Explicit finite original Emu.TagT word terms of each reconstructed
local target generator. Every spin/color coefficient and the common
path label is literal; no abstract source expansion callback. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Single N⊕Single N)]

theorem actualPortEmuPrefixSigmaSingleton432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(c:Slot)(ord:Lattice.Order):
    actualPortEmuPrefixSigmaWord432 J o U t R [(z,⟨b,c,ord⟩)]=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
        (actualPortEmuDressedSigmaLeg432 J o U t R z b c ord):=by
  unfold actualPortEmuDressedSigmaLeg432
  rw [actualPortSigmaEmbIota432]
  have h:=actualPortEmuOriginalSigmaEndpoint432 J o U t R ((z,⟨b,c,ord⟩):YM.CF.Emu.TagT)
  change actualPortSignedReaderVector432 J (YM.CF.Emu.nac o U t R (z,⟨b,c,ord⟩))=
      actualPortEmuSigmaEndpoint432 J o U t R (z,⟨b,c,ord⟩) at h
  simp [actualPortEmuPrefixSigmaWord432,actualPortSigmaLinearWord432,h]

variable {m B:Side}

def actualPortOriginalDressedTargetGenTerms432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(a:Slot)(ord:Lattice.Order):List ActualPortEmuWordTerm432:=
  let N:=CSide m B
  let y:=o+wrap N z
  let j:Single N:=((y,b),a)
  let g:=(travel U (node o) (leap z ord))⁻¹*t
  (Finset.univ:Finset (SpinIdx×Slot)).toList.map fun p=>
    ((∑ i:Slot,actualPortEmuInverseSourceColor432 p.1 g p.2 i*
      actualPortOriginalSigmaBasisCoeff432 X ((y,p.1),i) j),[(z,⟨p.1,p.2,ord⟩)])

theorem actualPortOriginalDressedTargetGenTermsEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(a:Slot)(ord:Lattice.Order)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    actualPortEmuPrefixWordEval432 J o U t R
      (actualPortOriginalDressedTargetGenTerms432 X o U t R z b a ord)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
        (actualPortOriginalDressedTargetGen432 X o U t R z b a ord):=by
  intro N J
  unfold actualPortEmuPrefixWordEval432 actualPortOriginalDressedTargetGenTerms432 actualPortOriginalDressedTargetGen432
  dsimp only
  rw [List.map_map,Finset.sum_map_toList,Fintype.sum_prod_type]
  simp only [Function.comp_apply,map_sum,map_smul]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro d hd
  rw [actualPortEmuPrefixSigmaSingleton432]
end
end Paper
#print axioms Paper.actualPortEmuPrefixSigmaSingleton432
#print axioms Paper.actualPortOriginalDressedTargetGenTermsEval432
