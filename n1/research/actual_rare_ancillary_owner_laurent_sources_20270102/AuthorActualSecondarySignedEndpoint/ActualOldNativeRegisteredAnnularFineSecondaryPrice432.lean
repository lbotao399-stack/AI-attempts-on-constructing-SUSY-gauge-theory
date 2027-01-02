import ActualOldNativeAnnularSecondaryHitRoster432
import ActualOldNativeRegisteredHeldPullFixedCore432
import ActualOldNativeSignedFullDirectionalDQ432
/-! Exact same registered original signed fine secondary row: its
true coefficient is ell(Uheld), while the original affine row
uses ell(Ubar) times the genuine physical signed DF. Same copied
M carry and W cancel. Local errors only on true finite lift hits;
the whole row variation has the exact physical coefficient
source, not an independent fitted matrix. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeRegisteredAnnularFineSecondaryPrice432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (Ubar:Config N.val)(W:Config M.val)(Q0 Q1:Config M.val)(R:ℕ)
    (w:ActualFrameInput N.val)(h:ActualOldNativeAffineChannel432)
    (f:RegisteredFace N.val)(c:Fin 3)
    (Fcap Rowcap Varcap Err:ℝ)(hFcap:0≤Fcap)(hRowcap:0≤Rowcap)
    (hVarcap:0≤Varcap)(hErr:0≤Err):
    let U0:=actualOldNativeAffineSignedField432 Ubar h
    let U1:=actualOldNativeAffineSignedField432 (actualOldPhysicalInsertedField432 Ubar w) h
    let Ws:=actualOldNativeAffineSignedField432 W h
    let X0:=registeredOrdinaryInput S step row v U0 U0 Ws
      (actualOldNativeAffineSignedField432 Q0 h) R
    let X1:=registeredOrdinaryInput S step row v U1 U0 Ws
      (actualOldNativeAffineSignedField432 Q1 h) R
    let F:=fun j:RegisteredFace N.val×Fin 3=>
      faceK U1 j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2
    let Fbar:=fun j:RegisteredFace N.val×Fin 3=>
      faceK U0 j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2
    let DF:=fun j:RegisteredFace N.val×Fin 3=>
      ∑q:ActualOldDirectCol432 N,w q*actualOldNativeAffinePhysicalColumn432 Ubar h
        (fun p=>actualNativeCurvatureJet U0 j.1.1 (orderedFaceAxis j.1.2 0)
          (orderedFaceAxis j.1.2 1) p.1 p.2 j.2) q
    let residual0:=X0.eval.fine (f,1,c)-pull X0.eval (.inl (f,1,c))
    let residual1:=X1.eval.fine (f,1,c)-pull X1.eval (.inl (f,1,c))
    let affine:=residual0+∑j:RegisteredFace N.val×Fin 3,X0.ell (f,c) j*DF j
    (∀j,actualOldNativeAnnularSecondaryHit432 f.1 j.1.1 R→|F j|≤Fcap)→
    (∀j,actualOldNativeAnnularSecondaryHit432 f.1 j.1.1 R→|F j-Fbar j-DF j|≤Err)→
    (∑j,|X0.ell (f,c) j|≤Rowcap)→
    (∑j,|X1.ell (f,c) j-X0.ell (f,c) j|≤Varcap)→
    |residual1-affine|≤Rowcap*Err+Varcap*Fcap:=by
  intro U0 U1 Ws X0 X1 F Fbar DF residual0 residual1 affine hF hE hRow hVar
  classical
  let T:=restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
  have hfold:=actualOldNativeAnnularSecondaryHitFold432 T U1 U0 R f.1 f.2 c
    (fun j:RegisteredFace N.val×Fin 3=>j.1.1) (fun j=>j.1.2) (fun j=>j.2) (fun j=>j.2)
    (fun j=>orderedFaceAxis j.1.2 0) (fun j=>orderedFaceAxis j.1.2 1)
    DF Fcap Rowcap Varcap Err hFcap hRowcap hVarcap hErr hF hE hRow hVar
  change |(∑j:RegisteredFace N.val×Fin 3,X1.ell (f,c) j*F j)-
    (∑j:RegisteredFace N.val×Fin 3,X0.ell (f,c) j*(Fbar j+DF j))|≤_ at hfold
  have hp:pull X1.eval (.inl (f,1,c))=pull X0.eval (.inl (f,1,c)):=
    actualOldNativeRegisteredHeldPullFixed432 S step row v U1 U0 U0 Ws
      (actualOldNativeAffineSignedField432 Q1 h) (actualOldNativeAffineSignedField432 Q0 h) R (.inl (f,1,c))
  have hf0:X0.eval.fine (f,1,c)=∑j:RegisteredFace N.val×Fin 3,X0.ell (f,c) j*Fbar j:=by
    simp [X0,Input.eval,physicalRows,registeredOrdinaryInput,Fbar,Matrix.mulVec,dotProduct]
  have hf1:X1.eval.fine (f,1,c)=∑j:RegisteredFace N.val×Fin 3,X1.ell (f,c) j*F j:=by
    simp [X1,Input.eval,physicalRows,registeredOrdinaryInput,F,Matrix.mulVec,dotProduct]
  have he:residual1-affine=(∑j:RegisteredFace N.val×Fin 3,X1.ell (f,c) j*F j)-
    (∑j:RegisteredFace N.val×Fin 3,X0.ell (f,c) j*(Fbar j+DF j)):=by
    unfold residual1 affine residual0
    rw [hp,hf0,hf1]
    simp_rw [mul_add,Finset.sum_add_distrib]
    ring
  rw [he]
  exact hfold
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredAnnularFineSecondaryPrice432
