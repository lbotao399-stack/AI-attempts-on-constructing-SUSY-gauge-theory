import ActualPortEmuSigmaInverse432
import ActualPortOriginalMarkedPolynomial432
/-! Actual original postC charge is site-local, so inverse target sigma
source maps to an old signed reader at the same actual physical site,
not an unchanged lower spin/color label. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {m B:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalPostCEntry432(X:Sheen m B)(i j:Single (CSide m B)):
    postC X i j=if i.1.1=j.1.1 then spinJ i.1.2 j.1.2 *
      Pair.fullM (hook X (node i.1.1)) i.2 j.2 else 0:=by
  let N:=CSide m B
  change Cfield (hook X ∘ node) (helix N i) (helix N j)=_
  simp [Cfield,localPair,jump_apply,helix,Matrix.kronecker_apply]

theorem actualPortOriginalLowerSignedGeneratorEntry432(X:Sheen m B)(i j:Single (CSide m B)):
    (actualPortSigmaLowerSigned432 (postC X*cutM (Tset (CSide m B))ᶜ) (Pi.single j 1)).2.ofLp i=
      if j∈(Tset (CSide m B))ᶜ then
        (if i.1.1=j.1.1 then spinJ i.1.2 j.1.2 * Pair.fullM (hook X (node i.1.1)) i.2 j.2 else 0)
      else 0:=by
  change (acts (postC X*cutM (Tset (CSide m B))ᶜ) (basisKet j)).ofLp i=_
  rw [basis_act,cutM,Matrix.mul_diagonal,actualPortOriginalPostCEntry432]
  split_ifs <;> simp_all

theorem actualPortOriginalPostCLocal432(X:Sheen m B)(i j:Single (CSide m B))
    (h:i.1.1≠j.1.1):postC X i j=0:=by
  let N:=CSide m B
  change Cfield (hook X ∘ node) (helix N i) (helix N j)=0
  simp [Cfield,jump_apply,helix,h,Ne.symm h]

theorem actualPortOriginalJLocal432(X:Sheen m B)(i j:Single (CSide m B))
    (h:i.1.1≠j.1.1):(postC X*cutM (Tset (CSide m B))ᶜ) i j=0:=by
  rw [cutM,Matrix.mul_diagonal,actualPortOriginalPostCLocal432 X i j h,zero_mul]

theorem actualPortOriginalLowerSigmaInverse432(X:Sheen m B)(v:Single (CSide m B)→ℂ)
    (hv:∀i∉(Tset (CSide m B))ᶜ,v i=0):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let J:=postC X*cutM s
    let w:=actualPortSigmaLowerSigned432 J v
    actualPortSignedReaderVector432 J w=v ∧ acts (tickA N) w.2=(0:Ket (Single N)):=by
  intro N s J w
  let C:=postC X
  have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hU0:C*star C=1:=(LxxX X).2
  have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
  have hB0:=actualPortMarkedComplementCommute432 s C hB
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hc hCr hU0 hB0
  have hcut:cutM sᶜ=tickA N:=by unfold s;rw [compl_compl,←touchP]
  constructor
  · exact actualPortSigmaLowerSignedInverse432 s J hSq v hv
  · rw [←hcut]
    exact actualPortSigmaLowerSignedKey432 s J hLeft v

theorem actualPortOriginalLowerSigmaSameSite432(X:Sheen m B)(y:Site (CSide m B))
    (v:Single (CSide m B)→ℂ)(hv:∀i,i.1.1≠y→v i=0):
    ∀i,i.1.1≠y→(actualPortSigmaLowerSigned432 (postC X*cutM (Tset (CSide m B))ᶜ) v).2.ofLp i=0:=
  actualPortSigmaLowerSignedSite432 (fun i:Single (CSide m B)=>i.1.1) _ (actualPortOriginalJLocal432 X) y v hv
end
end Paper
#print axioms Paper.actualPortOriginalPostCLocal432
#print axioms Paper.actualPortOriginalJLocal432
#print axioms Paper.actualPortOriginalLowerSigmaInverse432
#print axioms Paper.actualPortOriginalLowerSigmaSameSite432

#print axioms Paper.actualPortOriginalPostCEntry432
#print axioms Paper.actualPortOriginalLowerSignedGeneratorEntry432
