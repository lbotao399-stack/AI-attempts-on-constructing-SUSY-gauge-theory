import ActualOldNativeRegisteredSecondaryValueLocal432
/-! Literal original registered fine and coarse direct/secondary vector
value locality. No smoothness premise, and no external numeric ell. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowsBuild851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeRegisteredFineValueLocal432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U' Ubar Ubar':Config n)(W W' Q Q':Config m)(R:ℕ)(f:RegisteredFace n)(i:Fin 2)(c:Fin 3)
    (h:∀l∈actualOldNativeRegisteredSecondaryReadSet432 R f,U l=U' l):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    let Y:=registeredOrdinaryInput S step row v U' Ubar' W' Q' R
    X.eval.fine (f,i,c)=Y.eval.fine (f,i,c)∧∀j:RegisteredFace n×Fin 3,X.ell (f,c) j=Y.ell (f,c) j:=by
  intro X Y
  let F:=restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
  have hf:=actualOldNativeRegisteredFaceKValueLocal432 U U' f c (fun l hl=>h l
    (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))
  have hs:=actualOldNativeRegisteredSecondaryValueLocal432 F U U' R f c h
  refine ⟨?_,?_⟩
  · change (if i=0 then Real.sqrt row.cdfine*faceK U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c else
       ∑j:RegisteredFace n×Fin 3,actualCanonicalGaugeCoefficient F U R f.1 j.1.1 f.2 j.1.2 c j.2*
        faceK U j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2)=
      (if i=0 then Real.sqrt row.cdfine*faceK U' f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c else
       ∑j:RegisteredFace n×Fin 3,actualCanonicalGaugeCoefficient F U' R f.1 j.1.1 f.2 j.1.2 c j.2*
        faceK U' j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2)
    rw [hf,hs]
  · intro j
    exact actualOldNativeCanonicalGaugeValueLocal432 F U U' R f.1 j.1.1 f.2 j.1.2 c j.2
      (fun l hl=>h l (Finset.mem_union_left _ (Finset.mem_union_right _ hl)))

theorem actualOldNativeRegisteredCoarseValueLocal432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U' Ubar Ubar':Config n)(W W' Q Q':Config m)(R:ℕ)(f:RegisteredFace m)(i:Fin 2)(c:Fin 3)
    (h:∀l∈actualOldNativeRegisteredSecondaryReadSet432 (R/step.L) f,W l=W' l):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    let Y:=registeredOrdinaryInput S step row v U' Ubar' W' Q' R
    X.eval.coarse (f,i,c)=Y.eval.coarse (f,i,c):=by
  intro X Y
  let F:=restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot)
  have hf:=actualOldNativeRegisteredFaceKValueLocal432 W W' f c (fun l hl=>h l
    (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))
  have hs:=actualOldNativeRegisteredSecondaryValueLocal432 F W W' (R/step.L) f c h
  change (if i=0 then Real.sqrt row.cdout*faceK W f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c else
       ∑j:RegisteredFace m×Fin 3,actualCanonicalGaugeCoefficient F W (R/step.L) f.1 j.1.1 f.2 j.1.2 c j.2*
        faceK W j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2)=
      (if i=0 then Real.sqrt row.cdout*faceK W' f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c else
       ∑j:RegisteredFace m×Fin 3,actualCanonicalGaugeCoefficient F W' (R/step.L) f.1 j.1.1 f.2 j.1.2 c j.2*
        faceK W' j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2)
  rw [hf,hs]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineValueLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCoarseValueLocal432
