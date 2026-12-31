import ActualOldRegisteredVectorReadAgreement432

/-! Literal six physical scalar values on their own finite exact
structural read packets. This is the unweighted actual raw
physical energy before signed H counting, not owner sum or
arbitrary primitive. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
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
local notation "Eall" => actualOldRegisteredEAllReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R
local notation "Eout" => actualOldRegisteredCoarseEReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R
local notation "Pull" => actualOldRegisteredPullReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R
local notation "Carry" => actualOldRegisteredCarryReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R
local notation "Compl" => actualOldRegisteredComplReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R
local notation "Mread" => actualOldRegisteredMReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R
local notation "Nread" => actualOldRegisteredNReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R

theorem actualOldRegisteredFineEnergyReadEq432(p:F)
    (h:Agr (actualOldFineEnergyRead432 step R v.t v.tc v.rsel p)):
    fineEnergy X.eval p=fineEnergy X'.eval p:=by
  classical
  unfold actualOldFineEnergyRead432 at h
  have hf:=left _ _ (left _ _ h)
  have hs:=right _ _ (left _ _ h)
  have hb:=right _ _ h
  have hg:=actualOldRegisteredRawFaceReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R p hf
  have hm:=actualOldSelectorStructuralReadEq432 U U' v.t v.rsel p hs.raw
  change X.eval.mask p=X'.eval.mask p at hm
  have he:∀i c,X.eval.fine (p,i,c)=X'.eval.fine (p,i,c):=by
    intro i c
    exact Eall (.inl (p,i,c)) (left _ _ (member _ _ hb (i,c) (Finset.mem_univ _)))
  have hp:∀i c,pull X.eval (.inl (p,i,c))=pull X'.eval (.inl (p,i,c)):=by
    intro i c
    exact Pull (.inl (p,i,c)) (right _ _ (member _ _ hb (i,c) (Finset.mem_univ _)))
  have hr:X.eval.r p=X'.eval.r p:=congrArg chord hg
  simp [fineEnergy,fineBase,show X.eval.cd=X'.eval.cd from rfl,
    show X.eval.bf=X'.eval.bf from rfl,show X.eval.t=X'.eval.t from rfl,hr,hm,he,hp]

theorem actualOldRegisteredNoiseEnergyReadEq432(b:B)
    (h:Agr (actualOldNoiseEnergyRead432 step R v.tc v.rsel b)):
    noiseEnergy X.eval b=noiseEnergy X'.eval b:=by
  classical
  unfold actualOldNoiseEnergyRead432 at h
  have hg:=actualOldRegisteredNoiseReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R b (left _ _ h)
  have he:∀c,X.eval.noise (b,c)=X'.eval.noise (b,c):=fun c=>Eall (.inr (b,c)) (left _ _ h)
  have hp:∀c,pull X.eval (.inr (b,c))=pull X'.eval (.inr (b,c)):=
    fun c=>Pull (.inr (b,c)) (member _ _ (right _ _ h) c (Finset.mem_univ _))
  have hr:X.eval.n b=X'.eval.n b:=congrArg chord hg
  simp [noiseEnergy,noiseBase,show X.eval.κ=X'.eval.κ from rfl,hr,he,hp]

theorem actualOldRegisteredCoarseEnergyReadEq432(p:C)
    (h:Agr (actualOldCoarseEnergyRead432 step R v.tc v.rsel p)):
    coarseEnergy X.eval p=coarseEnergy X'.eval p:=by
  classical
  unfold actualOldCoarseEnergyRead432 at h
  have hg:=actualOldRegisteredCoarseFaceReadEq432 U U' Ubar Ubar' V V' Q Q'
    S step row v R p (left _ _ (left _ _ h))
  have hm:=actualOldSelectorStructuralReadEq432 V V' v.tc v.rsel p (right _ _ (left _ _ h)).coarse
  change X.eval.maskc p=X'.eval.maskc p at hm
  have he:∀i c,X.eval.coarse (p,i,c)=X'.eval.coarse (p,i,c):=by
    intro i c
    exact Eout (p,i,c) (left _ _ (member _ _ (right _ _ h) (i,c) (Finset.mem_univ _)))
  have hc:∀i c,carry X.eval (p,i,c)=carry X'.eval (p,i,c):=by
    intro i c
    exact Carry (p,i,c) (right _ _ (member _ _ (right _ _ h) (i,c) (Finset.mem_univ _)))
  have hr:X.eval.rc p=X'.eval.rc p:=congrArg chord hg
  simp [coarseEnergy,coarseBase,show X.eval.cdc=X'.eval.cdc from rfl,
    show X.eval.bc=X'.eval.bc from rfl,show X.eval.tc=X'.eval.tc from rfl,hr,hm,he,hc]

theorem actualOldRegisteredMismatchEnergyReadEq432(p:C)
    (h:Agr (actualOldMismatchEnergyRead432 step R v.tc v.rsel p)):
    mismatchEnergy X.eval p=mismatchEnergy X'.eval p:=by
  classical
  unfold actualOldMismatchEnergyRead432 at h
  unfold mismatchEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  let q:CC C:=(p,i,c)
  have hq:=member _ _ h (i,c) (Finset.mem_univ _)
  have hc:=Carry q (left _ _ (left _ _ hq))
  have he:=Eout q (right _ _ (left _ _ hq))
  have hm:(X.eval.Mᵀ *ᵥ eAll X.eval) q=(X'.eval.Mᵀ *ᵥ eAll X'.eval) q:=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro a _
    by_cases hpossible:actualOldMStructural432 step R a q
    · have ha:=member _ _ (right _ _ hq) a (by simp [q,hpossible])
      exact congrArg₂ (·*·) (Mread a q (left _ _ ha)) (Eall a (right _ _ ha))
    · change X.M a q*_=X'.M a q*_
      rw [actualOldRegisteredMStructuralZero432 S step row v U Ubar V Q R a q hpossible,
        actualOldRegisteredMStructuralZero432 S step row v U' Ubar' V' Q' R a q hpossible,zero_mul,zero_mul]
  change carry X.eval q*((X.eval.Mᵀ *ᵥ eAll X.eval) q-X.eval.coarse q)=
    carry X'.eval q*((X'.eval.Mᵀ *ᵥ eAll X'.eval) q-X'.eval.coarse q)
  rw [hc,he,hm]

theorem actualOldDefectVectorIdentity432(D:Rows F B C K):
    defectMatrix D*ᵥcarry D=carry D-D.Mᵀ*ᵥpull D-D.Nᵀ*ᵥcompl D:=by
  rw [defectMatrix,Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  rfl

theorem actualOldRegisteredDefectEnergyReadEq432(p:C)
    (h:Agr (actualOldDefectEnergyRead432 step R v.tc v.rsel p)):
    defectEnergy X.eval p=defectEnergy X'.eval p:=by
  classical
  unfold actualOldDefectEnergyRead432 at h
  unfold defectEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  let q:CC C:=(p,i,c)
  have hq:=member _ _ h (i,c) (Finset.mem_univ _)
  have hc:=Carry q (left _ _ (left _ _ hq))
  have hm:(X.eval.Mᵀ *ᵥ pull X.eval) q=(X'.eval.Mᵀ *ᵥ pull X'.eval) q:=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro a _
    by_cases hpossible:actualOldMStructural432 step R a q
    · have ha:=member _ _ (right _ _ (left _ _ hq)) a (by simp [q,hpossible])
      exact congrArg₂ (·*·) (Mread a q (left _ _ ha)) (Pull a (right _ _ ha))
    · change X.M a q*_=X'.M a q*_
      rw [actualOldRegisteredMStructuralZero432 S step row v U Ubar V Q R a q hpossible,
        actualOldRegisteredMStructuralZero432 S step row v U' Ubar' V' Q' R a q hpossible,zero_mul,zero_mul]
  have hn:(X.eval.Nᵀ *ᵥ compl X.eval) q=(X'.eval.Nᵀ *ᵥ compl X'.eval) q:=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro k _
    by_cases hpossible:actualOldNStructural432 step R k q
    · have hk:=member _ _ (right _ _ hq) k (by simp [q,hpossible])
      exact congrArg₂ (·*·) (Nread k q (left _ _ hk)) (Compl k (right _ _ hk))
    · change X.N k q*_=X'.N k q*_
      rw [actualOldRegisteredNStructuralZero432 S step row v U Ubar V Q R k q hpossible,
        actualOldRegisteredNStructuralZero432 S step row v U' Ubar' V' Q' R k q hpossible,zero_mul,zero_mul]
  change carry X.eval q*((defectMatrix X.eval*ᵥcarry X.eval) q)=
    carry X'.eval q*((defectMatrix X'.eval*ᵥcarry X'.eval) q)
  rw [actualOldDefectVectorIdentity432,actualOldDefectVectorIdentity432]
  simp only [Pi.sub_apply,hc,hm,hn]

def actualOldSixEnergyNumericalRead432(D:Rows F B C K)(key:ActualOldSixEnergyKey432 n m):ℝ:=
  match key with
  | .fine p=>fineEnergy D p
  | .noise b=>noiseEnergy D b
  | .coarse p=>coarseEnergy D p
  | .mismatch p=>mismatchEnergy D p
  | .complement k=>complementEnergy D k
  | .defect p=>defectEnergy D p

theorem actualOldSixEnergyStructuralReadEq432(key:ActualOldSixEnergyKey432 n m)
    (h:Agr (actualOldSixEnergyStructuralRead432 step R v.t v.tc v.rsel key)):
    actualOldSixEnergyNumericalRead432 X.eval key=actualOldSixEnergyNumericalRead432 X'.eval key:=by
  cases key with
  | fine p=>exact actualOldRegisteredFineEnergyReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R p h
  | noise b=>exact actualOldRegisteredNoiseEnergyReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R b h
  | coarse p=>exact actualOldRegisteredCoarseEnergyReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R p h
  | mismatch p=>exact actualOldRegisteredMismatchEnergyReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R p h
  | complement k=>have he:=Compl k h; simp [actualOldSixEnergyNumericalRead432,complementEnergy,he]
  | defect p=>exact actualOldRegisteredDefectEnergyReadEq432 U U' Ubar Ubar' V V' Q Q' S step row v R p h

end
end Step17Source.Occupied.Marked
