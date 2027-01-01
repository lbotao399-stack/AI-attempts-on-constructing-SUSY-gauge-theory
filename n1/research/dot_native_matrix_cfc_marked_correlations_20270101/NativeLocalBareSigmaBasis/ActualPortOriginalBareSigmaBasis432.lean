import ActualPortEmuBareSigmaBasis432
import ActualPortOriginalSigmaInverse432
import ActualPortEmuSigmaDressing432
/-! Actual site-local inverse basis coefficients of every target sigma
generator. Upper coefficient is identity; lower coefficient is -J.
This is the precise spin/color rebind, not unchanged lower labels. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {m B:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortOriginalSigmaBasisCoeff432(X:Sheen m B)(i j:Single (CSide m B)):ℂ:=
  let s:=(Tset (CSide m B))ᶜ
  let J:=postC X*cutM s
  if j∈s then -J i j else if i=j then 1 else 0

theorem actualPortOriginalSigmaBasisCoeffLocal432(X:Sheen m B)(i j:Single (CSide m B))
    (h:i.1.1≠j.1.1):actualPortOriginalSigmaBasisCoeff432 X i j=0:=by
  by_cases hj:j∈(Tset (CSide m B))ᶜ
  · simp [actualPortOriginalSigmaBasisCoeff432,hj,actualPortOriginalJLocal432 X i j h]
  · have hij:i≠j:=fun e=>h (congrArg (fun p:Single (CSide m B)=>p.1.1) e)
    simp [actualPortOriginalSigmaBasisCoeff432,hj,hij]

theorem actualPortOriginalSigmaBasisCut432(N:Side)(i:Single N):
    i∈(Tset N)ᶜ↔i.1.2∉plusHalf:=by
  simp [Tset,upperP,helix]

theorem actualPortOriginalOldBareLegEq432(X:Sheen m B)(i:Single (CSide m B)):
    actualPortEmuBareSigma432 (postC X*cutM (Tset (CSide m B))ᶜ) i.1.1 i.1.2 i.2=
      actualPortSigmaBareBasis432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ) i:=by
  rcases i with ⟨⟨y,b⟩,c⟩
  simp [actualPortEmuBareSigma432,actualPortSigmaBareBasis432,Tset,upperP,helix]

theorem actualPortOriginalSigmaBasisInverse432(X:Sheen m B)
    (j:Single (CSide m B)):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let C:=postC X
    let J:=C*cutM s
    ∑i,actualPortOriginalSigmaBasisCoeff432 X i j •
      ExteriorAlgebra.ι ℂ (actualPortSigmaBareBasis432 s J i)=actualPortGrassGen432 j:=by
  intro N s C J
  by_cases hj:j∈s
  · have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
    have hCr:cc C=C:=actualPortPostCReal432 N X
    have hU0:C*star C=1:=(LxxX X).2
    have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
    have hB0:=actualPortMarkedComplementCommute432 s C hB
    obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hc hCr hU0 hB0
    simpa [actualPortOriginalSigmaBasisCoeff432,show j∈(Tset (CSide m B))ᶜ from hj] using
      actualPortSigmaGrassLowerInverse432 s J hSq hLeft j hj
  · have h0:j∉(Tset (CSide m B))ᶜ:=hj
    simp [actualPortOriginalSigmaBasisCoeff432,h0,ite_smul,actualPortSigmaBareUpper432 s J j hj,actualPortGrassGen432]

theorem actualPortOriginalLocalSigmaBasisInverse432(X:Sheen m B)
    (j:Single (CSide m B)):
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    ∑ b:SpinIdx,∑ a:Slot,actualPortOriginalSigmaBasisCoeff432 X ((j.1.1,b),a) j •
      ExteriorAlgebra.ι ℂ (actualPortEmuBareSigma432 J j.1.1 b a)=actualPortGrassGen432 j:=by
  intro N J
  have h:=actualPortOriginalSigmaBasisInverse432 X j
  dsimp only at h
  simp_rw [←actualPortOriginalOldBareLegEq432 X] at h
  rw [Fintype.sum_prod_type] at h
  -- Single = (site × spin) × color: first exchange the product's finite sum.
  have h0:(∑ a:Site N×SpinIdx,∑ b:Slot,actualPortOriginalSigmaBasisCoeff432 X (a,b) j •
      ExteriorAlgebra.ι ℂ (actualPortEmuBareSigma432 J a.1 a.2 b))=actualPortGrassGen432 j:=h
  rw [Fintype.sum_prod_type] at h0
  rw [sum_eq_single j.1.1] at h0
  · exact h0
  · intro y hy hne
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro a ha
    rw [actualPortOriginalSigmaBasisCoeffLocal432 X ((y,b),a) j hne,zero_smul]
  · simp
end
end Paper
#print axioms Paper.actualPortOriginalSigmaBasisCoeffLocal432
#print axioms Paper.actualPortOriginalSigmaBasisCut432
#print axioms Paper.actualPortOriginalOldBareLegEq432
#print axioms Paper.actualPortOriginalSigmaBasisInverse432
#print axioms Paper.actualPortOriginalLocalSigmaBasisInverse432
