import ActualOldRawStraightReversePhysical432

/-! Direct actual canonical raw bond connector geometry under
literal signed positive stored link reindex. Whole ordered
J-fold tag moves the SAME shared patch member; reversing
a negative coarse axis swaps the two real endpoint frames
and inverts the true L-step line. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "Lift"=>(T.sites actualFirstIdentityChannel432).lift
variable (p:ℕ)(hp:0<p)
variable (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j∧
  Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
variable (hLift:Function.Injective Lift)
variable (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:I,Lift i=actualOldFramePatchOffset432 p x)
variable (hOddL:2*(step.L/2)=step.L-1)(hCap:step.J*(step.L/2)≤(p-1)/2)
variable (hOddP:2*(p/2)=p-1)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldRawCanonicalSmoothedGeometry432 T p hp hinside hLift hcomplete hOddL hCap δF δQ Cn
local notation "P"=>actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h
local notation "EA"=>actualOldSignedRawSiteTagPairEquiv432 T p hp hinside hLift hcomplete h
local notation "EB"=>actualOldSignedSmoothedOffsetEquiv432 step.L h.1 h.2 step.J
local notation "mem"=>actualOldRawSmoothedMember432 T p hp hinside hLift hcomplete hOddL hCap
local notation "Ac"=>actualOldSignedNativeOrientedStart432 cutC h
local notation "E" => actualOldOrdinarySignedNativeStored432 cutC h
local notation "r"=>(T.sites actualFirstIdentityChannel432).r0
variable (U:Config N.val)
local notation "Uh"=>actualOldOrdinarySignedNativeField432 N cutF U h
variable (strictUnique:∀y:Site M.val,rawSiteOK432 G U y→∀f:I→SU2,
    f r=1→(∀g:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) g)→f=rawRootedMin432 G U y)
variable (a:Site M.val→I×FrameOrder)
local notation "a'"=>actualOldRawTagArrayEquiv432 (actualOldSignedNativeOrientedStartEquiv432 cutC h)
  (fun _=>EA) a

theorem actualOldRawCanonicalCoarseStoredEndpoints432(e:Link M.val):
    if h.2 e.2 then
      ((E e).1=Ac e.1∧advance (E e).1 (E e).2=Ac (advance e.1 e.2))
    else
      ((E e).1=Ac(advance e.1 e.2)∧advance (E e).1 (E e).2=Ac e.1):=by
  have hs:=actualOldSignedNativePositiveStored432 cutC h e.1 e.2
  have he:=actualOldSignedNativeStepEnd432 cutC h e.1 (.inl e.2)
  by_cases hi:h.2 e.2
  · simp [hi,hs,actualOldSignedPhysicalStep432,stepEnd] at he ⊢
    exact he.symm
  · simp [hi,hs,actualOldSignedPhysicalStep432,stepEnd,retreatAdvanceCancel] at he ⊢
    exact he.symm

/-- The actual shared patch offset member moves exactly with
the genuine J smoothing label. For a negative axis, both
selected endpoint frames and the true straight transport
are inverted in opposite order, giving the true raw Q link. -/
theorem actualOldRawCanonicalSignedConnector432(e:Link M.val)(b:ActualOldSmoothedOffset432 step.L step.J):
    rawConnector432 G U a' (E e) (EB b)=
      actualOldRawConnectorMove432 1 1 (!h.2 e.2) (rawConnector432 G Uh a e b):=by
  have hm:P(mem b)=mem(EB b):=
    actualOldRawSmoothedMemberMove432 T p hp hinside hLift hcomplete hOddL hCap hOddP h b
  have hframe:=actualOldRawCanonicalSignedSelectedFrame432 T p hp hinside hLift hcomplete
    hOddL hCap hOddP cutC h δF δQ Cn U strictUnique a
  have hline:=actualOldSignedNativeRawTransport432 cutF h U
    (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (Lift(mem b))))
    (List.replicate step.L (.inl e.2))
  rw [actualOldSignedRawSharedMemberSite432 T cutC h P
    (actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h),hm] at hline
  have he:=actualOldRawCanonicalCoarseStoredEndpoints432 T cutC h e
  have ha:=actualOldSignedNativeStoredAxis432 cutC h e
  by_cases hs:h.2 e.2
  · have he0:(E e).1=Ac e.1∧advance (E e).1 (E e).2=Ac(advance e.1 e.2):=by simpa [hs] using he
    simp [actualOldSignedPhysicalStep432,hs,List.map_replicate] at hline
    unfold rawConnector432
    simp only [actualOldRawCanonicalSmoothedGeometry432,actualOldRawSharedLiftPredictorGeometry432]
    rw [he0.1,he0.2,←hm,←hframe,←hframe,hm,ha,←hline]
    simp [actualOldRawConnectorMove432,hs]
  · have he0:(E e).1=Ac(advance e.1 e.2)∧advance (E e).1 (E e).2=Ac e.1:=by simpa [hs] using he
    simp [actualOldSignedPhysicalStep432,hs,List.map_replicate] at hline
    have hend:=actualOldRawSharedLiftConnectorEndpoint432 T (E e) (mem(EB b))
    rw [he0.2] at hend
    have hinv:=actualOldRawStraightReverseTransport432 U
      (endSigned (fineCenter step.L step.hL hNM (E e).1) (canonicalRoute (Lift(mem(EB b)))))
      (E e).2 step.L
    rw [hend,ha,←hline] at hinv
    unfold rawConnector432
    simp only [actualOldRawCanonicalSmoothedGeometry432,actualOldRawSharedLiftPredictorGeometry432]
    rw [he0.1,he0.2,←hm,←hframe,←hframe,hm]
    simp [actualOldRawConnectorMove432,hs,←inv_eq_iff_eq_inv.mpr hinv,mul_inv_rev]
    group

end
end Step17Source.Occupied.Marked
