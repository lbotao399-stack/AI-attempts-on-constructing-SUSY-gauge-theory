import ActualOldRegisteredEnergyReadAgreement432

/-! Actual physical EAll, Carry, Pull and complement read
equality on their complete literal structural packets.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F" => RegisteredFace n
local notation "B" => RegisteredBond m
local notation "C" => RegisteredFace m
local notation "K" => RegisteredComplement m
variable (U U' Ubar Ubar':Config n)(V V':Config m)(Q Q':B→SU2)
local notation "Agr" => ActualOldPacketAgreement432 U U' Ubar Ubar' V V' Q Q'
local notation "left" => actualOldPacketAgreeUnionLeft432 U U' Ubar Ubar' V V' Q Q'
local notation "right" => actualOldPacketAgreeUnionRight432 U U' Ubar Ubar' V V' Q Q'
local notation "member" => actualOldPacketAgreeBiUnion432 U U' Ubar Ubar' V V' Q Q'
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
  (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar V Q R
local notation "X'" => registeredOrdinaryInput S step row v U' Ubar' V' Q' R

theorem actualOldRegisteredFineEReadEq432(p:FC F)
    (h:Agr (actualOldFineERead432 R p)):X.eval.fine p=X'.eval.fine p:=by
  classical
  by_cases hp:p.2.1=0
  · have h0:Agr (actualOldRawFacePacket432 p.1):=by simpa [actualOldFineERead432,hp] using h
    have he:=actualOldRegisteredRawFaceReadEq432 U U' Ubar Ubar' V V' Q Q'
      S step row v R p.1 h0
    simp [Input.eval,physicalRows,hp,registeredOrdinaryInput,faceK,Input.fineGroup] at he ⊢
    rw [he]
  · rw [actualOldFineERead432,if_neg hp] at h
    simp only [Input.eval,physicalRows,hp,if_false,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq:actualOldSameLevelPossible432 R p.1.1 q.1.1
    · have hq0:=member _ _ h q.1 (by simp [hq])
      have hpath:∀e∈actualOldSameLevelEntryReads432 R p.1.1 q.1.1,U e=U' e:=
        fun e he=>hq0.raw e (by simp [he])
      have hface:∀e∈actualOldRegisteredFaceReads432 q.1,U e=U' e:=
        fun e he=>hq0.raw e (by simp [he])
      have hm:=actualOldSameLevelEntryReadEq432
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
        U U' R p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2 hpath
      have hk:=actualOldRegisteredFaceReadEq432 U U' q.1 hface
      change X.ell (p.1,p.2.2) q*faceK U q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2=
        X'.ell (p.1,p.2.2) q*faceK U' q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2
      exact congrArg₂ (·*·) hm (congrArg (fun g=>curvature g q.2) hk)
    · have hm:=actualOldSameLevelStructuralZero432
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
        U R p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2 hq
      have hm':=actualOldSameLevelStructuralZero432
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
        U' R p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2 hq
      change X.ell (p.1,p.2.2) q*_=X'.ell (p.1,p.2.2) q*_
      rw [show X.ell (p.1,p.2.2) q=0 from hm,show X'.ell (p.1,p.2.2) q=0 from hm',zero_mul,zero_mul]

theorem actualOldRegisteredCoarseEReadEq432(p:CC C)
    (h:Agr (actualOldCoarseERead432 (R/step.L) p)):X.eval.coarse p=X'.eval.coarse p:=by
  classical
  by_cases hp:p.2.1=0
  · have h0:Agr (actualOldCoarseFacePacket432 p.1):=by simpa [actualOldCoarseERead432,hp] using h
    have he:=actualOldRegisteredCoarseFaceReadEq432 U U' Ubar Ubar' V V' Q Q'
      S step row v R p.1 h0
    simp [Input.eval,physicalRows,hp,registeredOrdinaryInput,faceK,Input.coarseGroup] at he ⊢
    rw [he]
  · rw [actualOldCoarseERead432,if_neg hp] at h
    simp only [Input.eval,physicalRows,hp,if_false,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro q _
    let F0:=restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot)
    by_cases hq:actualOldSameLevelPossible432 (R/step.L) p.1.1 q.1.1
    · have hq0:=member _ _ h q.1 (by simp [hq])
      have hpath:∀e∈actualOldSameLevelEntryReads432 (R/step.L) p.1.1 q.1.1,V e=V' e:=
        fun e he=>hq0.coarse e (by simp [he])
      have hface:∀e∈actualOldRegisteredFaceReads432 q.1,V e=V' e:=
        fun e he=>hq0.coarse e (by simp [he])
      have hm:=actualOldSameLevelEntryReadEq432 F0 V V' (R/step.L) p.1.1 q.1.1
        p.1.2 q.1.2 p.2.2 q.2 hpath
      have hk:=actualOldRegisteredFaceReadEq432 V V' q.1 hface
      change X.ellc (p.1,p.2.2) q*faceK V q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2=
        X'.ellc (p.1,p.2.2) q*faceK V' q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2
      exact congrArg₂ (·*·) hm (congrArg (fun g=>curvature g q.2) hk)
    · have hm:=actualOldSameLevelStructuralZero432 F0 V (R/step.L) p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2 hq
      have hm':=actualOldSameLevelStructuralZero432 F0 V' (R/step.L) p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2 hq
      change X.ellc (p.1,p.2.2) q*_=X'.ellc (p.1,p.2.2) q*_
      rw [show X.ellc (p.1,p.2.2) q=0 from hm,show X'.ellc (p.1,p.2.2) q=0 from hm',zero_mul,zero_mul]

theorem actualOldRegisteredEAllReadEq432(a:InputRow F B)
    (h:Agr (actualOldEAllRead432 R a)):eAll X.eval a=eAll X'.eval a:=by
  cases a with
  | inl p=>exact actualOldRegisteredFineEReadEq432 U U' Ubar Ubar' V V' Q Q'
      S step row v R p h
  | inr b=>
    have he:=actualOldRegisteredNoiseReadEq432 U U' Ubar Ubar' V V' Q Q'
      S step row v R b.1 h
    change Real.sqrt step.κ*curvature (X.noiseGroup b.1) b.2=
      Real.sqrt step.κ*curvature (X'.noiseGroup b.1) b.2
    rw [he]

theorem actualOldRegisteredCarryReadEq432(q:CC C)
    (h:Agr (actualOldCarryRead432 (R/step.L) v.tc v.rsel q)):
    carry X.eval q=carry X'.eval q:=by
  classical
  unfold actualOldCarryRead432 at h
  have he:=actualOldRegisteredCoarseEReadEq432 U U' Ubar Ubar' V V' Q Q'
    S step row v R q (left _ _ h)
  have h2:=right _ _ h
  by_cases hq:q.2.1=0
  · have hg:=actualOldRegisteredCoarseFaceReadEq432 U U' Ubar Ubar' V V' Q Q'
      S step row v R q.1 (by simpa [hq] using h2)
    change (if q.2.1=0 then clamp v.tc (chord (X.coarseGroup q.1))*X.eval.coarse q else _)=_
    simp [carry,coarseCarry,hq,he,show X.eval.rc q.1=chord (X.coarseGroup q.1) from rfl,
      show X'.eval.rc q.1=chord (X'.coarseGroup q.1) from rfl,hg]
  · have h0:∀e∈actualOldSelectorTestReads432 v.tc v.rsel q.1,V e=V' e:=by
      simpa [hq] using h2.coarse
    have hm:=actualOldSelectorStructuralReadEq432 V V' v.tc v.rsel q.1 h0
    change X.eval.maskc q.1=X'.eval.maskc q.1 at hm
    unfold carry coarseCarry
    simp [hq,hm,he]

theorem actualOldRegisteredPullReadEq432(a:InputRow F B)
    (h:Agr (actualOldPullRead432 step R v.tc v.rsel a)):pull X.eval a=pull X'.eval a:=by
  classical
  unfold actualOldPullRead432 at h
  unfold pull Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:actualOldMStructural432 step R a q
  · have h0:=member _ _ h q (by simp [hq])
    exact congrArg₂ (·*·)
      (actualOldRegisteredMReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R a q (left _ _ h0))
      (actualOldRegisteredCarryReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R q (right _ _ h0))
  · change X.M a q*_=X'.M a q*_
    rw [actualOldRegisteredMStructuralZero432 S step row v U Ubar V Q R a q hq,
      actualOldRegisteredMStructuralZero432 S step row v U' Ubar' V' Q' R a q hq,zero_mul,zero_mul]

theorem actualOldRegisteredComplReadEq432(k:K)
    (h:Agr (actualOldComplRead432 step R v.tc v.rsel k)):compl X.eval k=compl X'.eval k:=by
  classical
  unfold actualOldComplRead432 at h
  unfold compl Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:actualOldNStructural432 step R k q
  · have h0:=member _ _ h q (by simp [hq])
    exact congrArg₂ (·*·)
      (actualOldRegisteredNReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R k q (left _ _ h0))
      (actualOldRegisteredCarryReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R q (right _ _ h0))
  · change X.N k q*_=X'.N k q*_
    rw [actualOldRegisteredNStructuralZero432 S step row v U Ubar V Q R k q hq,
      actualOldRegisteredNStructuralZero432 S step row v U' Ubar' V' Q' R k q hq,zero_mul,zero_mul]

end
end Step17Source.Occupied.Marked
