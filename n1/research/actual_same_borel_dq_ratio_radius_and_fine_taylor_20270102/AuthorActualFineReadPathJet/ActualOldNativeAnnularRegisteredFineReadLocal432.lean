import ActualOldNativeAnnularSecondaryCoefficientReadLocal432
import ActualOldNativeAnnularPrimaryInSecondaryReads432
import ActualOldNativeAnnularSecondaryReadLocal432
import ActualOldNativeRegisteredHeldPullFixedCore432
import OriginalActualAnnularAffineReserve851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualAnnularAffineReserve851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- The literal original registered fine row, both actual fine
components, depends only on the complete true cut reads identified
by the local physical arc. The same copied carry remains fixed,
irrespective of the moving raw Q which is not read by these rows. -/
theorem actualOldNativeAnnularRegisteredFineReadLocal432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U V Ubar:Config n)(W Q Q':Config m)(R:ℕ)
    (f:RegisteredFace n)(c:Fin 3)
    (hRead:∀e∈actualOldNativeAnnularSecondaryReadSet432 f.1 R,U e=V e):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    let Y:=registeredOrdinaryInput S step row v V Ubar W Q' R
    (∀i:Fin 2,trueFineResidual X f i c=trueFineResidual Y f i c)∧
    (∀j:RegisteredFace n×Fin 3,X.ell (f,c) j=Y.ell (f,c) j):=by
  intro X Y
  let T:=restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
  have hF:faceK U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c=
      faceK V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c:=by
    unfold faceK
    rw [←actualOldNativeAnnularFineFaceRoute432,←actualOldNativeAnnularFineFaceRoute432]
    rw [actualTransportReads U V _ _ (fun e he=>hRead e
      (actualOldNativeAnnularPrimaryInSecondaryReads432 f.1 R _ _ e he))]
  have hS:∑j:RegisteredFace n×Fin 3,X.ell (f,c) j*
        faceK U j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2=
      ∑j:RegisteredFace n×Fin 3,Y.ell (f,c) j*
        faceK V j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2:=by
    exact actualOldNativeAnnularSecondaryRowReadLocal432 T U V R f.1 f.2 c
      (fun j:RegisteredFace n×Fin 3=>j.1.1) (fun j=>j.1.2) (fun j=>j.2)
      (fun j=>j.2) (fun j=>orderedFaceAxis j.1.2 0) (fun j=>orderedFaceAxis j.1.2 1) hRead
  refine ⟨?_,?_⟩
  · intro i
    unfold trueFineResidual
    rw [actualOldNativeRegisteredHeldPullFixed432 S step row v U V Ubar W Q Q' R (.inl (f,i,c))]
    fin_cases i
    · change Real.sqrt row.cdfine*faceK U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c-_=
        Real.sqrt row.cdfine*faceK V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c-_
      rw [hF]
    · change X.eval.fine (f,1,c)-pull Y.eval (.inl (f,1,c))=Y.eval.fine (f,1,c)-pull Y.eval (.inl (f,1,c))
      have hx:X.eval.fine (f,1,c)=∑j:RegisteredFace n×Fin 3,X.ell (f,c) j*
          faceK U j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2:=by
        simp [X,Input.eval,physicalRows,registeredOrdinaryInput,Matrix.mulVec,dotProduct]
      have hy:Y.eval.fine (f,1,c)=∑j:RegisteredFace n×Fin 3,Y.ell (f,c) j*
          faceK V j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2:=by
        simp [Y,Input.eval,physicalRows,registeredOrdinaryInput,Matrix.mulVec,dotProduct]
      rw [hx,hy,hS]
  · intro j
    exact actualOldNativeAnnularSecondaryCoefficientReadLocal432 T U V R f.1 j.1.1 f.2 j.1.2 c j.2 hRead
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRegisteredFineReadLocal432
