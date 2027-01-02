import ActualMandatoryRawSixReplayJan02
import B7ActualOldAnalyticShortSixRow432
import B7ActualOldCurrentGaugeCorePhysicalReads432

/-! Actual analytic short six-row comparison at a fixed outer
V/Ubar, same original unmasked raw six worker and true
analytic minimizing Q on its exact small numerical read
packet. Source candidate; no new mask or fitted field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[DecidableEq I]
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
  (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(R:ℕ)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U U' Ubar:Config N.val)(V:Config M.val)
variable (h:ActualFirstSignedChannel432)
local notation "US"=>actualOldOrdinarySignedNativeField432 N cutF U h
local notation "US'"=>actualOldOrdinarySignedNativeField432 N cutF U' h
local notation "UB"=>actualOldOrdinarySignedNativeField432 N cutF Ubar h
local notation "VS"=>actualOldOrdinarySignedNativeField432 M cutC V h
local notation "QS"=>actualOldOrdinarySignedNativeField432 M cutC (actualOldAnalyticMinQ432 G U) h
local notation "QS'"=>actualOldOrdinarySignedNativeField432 M cutC (actualOldAnalyticMinQ432 G U') h
local notation "X"=>registeredOrdinaryInput S step row v US UB VS QS R
local notation "X'"=>registeredOrdinaryInput S step row v US' UB VS QS' R
local notation "Agr"=>ActualOldPacketAgreement432 US US' UB UB VS VS QS QS'
local notation "left"=>actualOldPacketAgreeUnionLeft432 US US' UB UB VS VS QS QS'
local notation "right"=>actualOldPacketAgreeUnionRight432 US US' UB UB VS VS QS QS'
local notation "member"=>actualOldPacketAgreeBiUnion432 US US' UB UB VS VS QS QS'
local notation "Eall"=>actualOldRegisteredEAllReadEq432 US US' UB UB VS VS QS QS' S step row v R
local notation "Mread"=>actualOldRegisteredMReadEq432 US US' UB UB VS VS QS QS' S step row v R

/-- The copied transport M/N and coarse row are literally
fixed; only the actual fine and noise vectors depend on the
new analytic fine fill. The original six structural packet
proves those local values even in a mismatch contraction. -/
theorem actualExplicitAnalyticRawSixReplayJan02(p:RawRow F B C K)
    (hread:∀e∈(actualOldCurrentRawEnergyStructuralPacket432 (I:=I)
      step cutF cutC G R v.t v.tc v.rsel h true p).raw,U e=U' e):
    actualOldAnalyticRawValue432 X.eval p=actualOldAnalyticRawValue432 X'.eval p:=by
  classical
  let P:=actualOldSixEnergyStructuralRead432 step R v.t v.tc v.rsel (actualOldRawRowEnergyKey432 p)
  have hA:Agr P:=by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,?_⟩
    · intro e he
      have he0:actualOldOrdinarySignedNativeStored432 cutF h e∈
          (actualOldCurrentRawEnergyStructuralPacket432 (I:=I)
            step cutF cutC G R v.t v.tc v.rsel h true p).raw:=by
        unfold actualOldCurrentRawEnergyStructuralPacket432 actualOldStructuralPacketToCurrent432
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hread _ he0]
    · intro e he
      let q:=actualOldOrdinarySignedNativeStored432 cutC h e
      have hQ:∀l∈actualOldMinQNumericalReads432 G q,U l=U' l:=by
        intro l hl
        apply hread l
        unfold actualOldCurrentRawEnergyStructuralPacket432 actualOldStructuralPacketToCurrent432
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_image.mpr ⟨e,he,rfl⟩,hl⟩
      have hp:=actualOldMinQNumericalReadEq432 G U U' q hQ
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hp]
  have hM:X.eval.M=X'.eval.M:=rfl
  have hN:X.eval.N=X'.eval.N:=rfl
  have hC:X.eval.coarse=X'.eval.coarse:=rfl
  have hrc:X.eval.rc=X'.eval.rc:=rfl
  have hPull:actualOldAnalyticPull432 X.eval=actualOldAnalyticPull432 X'.eval:=by
    unfold actualOldAnalyticPull432
    rw [hM,hC]
  rcases p with p|b|q|q|k|q
  · change Agr (actualOldFineEnergyRead432 step R v.t v.tc v.rsel p) at hA
    unfold actualOldFineEnergyRead432 at hA
    have hf:=left _ _ (left _ _ hA)
    have hb:=right _ _ hA
    have hg:=actualOldRegisteredRawFaceReadEq432 US US' UB UB VS VS QS QS' S step row v R p hf
    have hr:X.eval.r p=X'.eval.r p:=congrArg chord hg
    have he:∀i c,X.eval.fine (p,i,c)=X'.eval.fine (p,i,c):=by
      intro i c
      exact Eall (.inl (p,i,c)) (left _ _ (member _ _ hb (i,c) (Finset.mem_univ _)))
    simp [actualOldAnalyticRawValue432,actualOldAnalyticFineBase432,hr,he,hPull]
  · change Agr (actualOldNoiseEnergyRead432 step R v.tc v.rsel b) at hA
    unfold actualOldNoiseEnergyRead432 at hA
    have hg:=actualOldRegisteredNoiseReadEq432 US US' UB UB VS VS QS QS' S step row v R b (left _ _ hA)
    have he:∀c,X.eval.noise (b,c)=X'.eval.noise (b,c):=fun c=>Eall (.inr (b,c)) (left _ _ hA)
    have hr:X.eval.n b=X'.eval.n b:=congrArg chord hg
    simp [actualOldAnalyticRawValue432,noiseBase,hr,he,hPull]
  · simp [actualOldAnalyticRawValue432,actualOldAnalyticCoarseBase432,hC,hrc]
  · change Agr (actualOldMismatchEnergyRead432 step R v.tc v.rsel q) at hA
    unfold actualOldMismatchEnergyRead432 at hA
    unfold actualOldAnalyticRawValue432
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro c _
    let p:CC C:=(q,i,c)
    have hq:=member _ _ hA (i,c) (Finset.mem_univ _)
    have hm:(X.eval.Mᵀ *ᵥ eAll X.eval) p=(X'.eval.Mᵀ *ᵥ eAll X'.eval) p:=by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha:actualOldMStructural432 step R a p
      · have hh:=member _ _ (right _ _ hq) a (by simp [p,ha])
        exact congrArg₂ (·*·) (Mread a p (left _ _ hh)) (Eall a (right _ _ hh))
      · change X.M a p*_=X'.M a p*_
        rw [actualOldRegisteredMStructuralZero432 S step row v US UB VS QS R a p ha,
          actualOldRegisteredMStructuralZero432 S step row v US' UB VS QS' R a p ha,zero_mul,zero_mul]
    rw [hC,hm]
  · simp [actualOldAnalyticRawValue432,actualOldAnalyticCompl432,hN,hC]
  · simp [actualOldAnalyticRawValue432,defectMatrix,hM,hN,hC]

end
end Step17Source.Occupied.Marked
