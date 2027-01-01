import ActualOldRawCanonicalSmoothedGeometry432

/-! Joint literal actual canonical raw predictor site
geometry: same true shared lifted table, actual native
signed field pullback and canonical tag alphabets. Direct
pair/root/axial equations feed the original strict unique
rooted-frame receiver. Source-only. -/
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
local notation "O"=>actualOldSignedFrameOrderEquiv432 h
local notation "EA"=>actualOldSignedRawSiteTagPairEquiv432 T p hp hinside hLift hcomplete h
local notation "A"=>actualOldSignedNativeOrientedStart432 cutC h
local notation "r"=>(T.sites actualFirstIdentityChannel432).r0
variable (U:Config N.val)
local notation "Uh"=>actualOldOrdinarySignedNativeField432 N cutF U h

theorem actualOldRawCanonicalSignedMemberLift432(i:I):
    Lift(P i)=actualStationaryHLift h (Lift i):=
  actualOldSignedRawPatchMemberLift432 T p hp hinside hLift hcomplete hOddP h i

theorem actualOldRawCanonicalSignedRoot432:P r=r:=by
  apply hLift
  rw [actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h]
  simp [(T.sites actualFirstIdentityChannel432).rootLift,actualStationaryHLift]

theorem actualOldRawCanonicalSignedPair432(y:Site M.val)(i j:I)(o:FrameOrder):
    rawPair432 G Uh y i j o=rawPair432 G U (A y) (P i) (P j) (O o):=by
  exact actualOldSignedRawSharedPair432 T cutC h P
    (actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h) U y i j o

theorem actualOldRawCanonicalSignedRootPath432(y:Site M.val)(i:I)(o:FrameOrder):
    rawRoot432 G Uh y i o=rawRoot432 G U (A y) (P i) (O o):=by
  have hp0:=actualOldSignedRawSharedPair432 T cutC h P
    (actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h) U y r i o
  rw [actualOldRawCanonicalSignedRoot432 T p hp hinside hLift hcomplete hOddP h] at hp0
  simpa [rawRoot432,actualOldRawCanonicalSmoothedGeometry432,actualOldRawSharedLiftPredictorGeometry432,
    (T.sites actualFirstIdentityChannel432).rootLift] using hp0

theorem actualOldRawCanonicalSignedAxial432(y:Site M.val)(a:I×FrameOrder)(i:I):
    rawAxial432 G Uh y a i=rawAxial432 G U (A y) (EA a) (P i):=by
  have h0:=actualOldSignedRawSharedPair432 T cutC h P
    (actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h) U y a.1 r a.2
  have h1:=actualOldSignedRawSharedPair432 T cutC h P
    (actualOldRawCanonicalSignedMemberLift432 T p hp hinside hLift hcomplete hOddP h) U y a.1 i a.2
  rw [actualOldRawCanonicalSignedRoot432 T p hp hinside hLift hcomplete hOddP h] at h0
  change (signedTransport Uh _ (actualOrderedLiftRoute a.2 _))⁻¹*
    signedTransport Uh _ (actualOrderedLiftRoute a.2 _)=_
  unfold rawAxial432
  simp only [actualOldRawCanonicalSmoothedGeometry432,actualOldRawSharedLiftPredictorGeometry432,
    actualOldSignedRawSiteTagPairEquiv432,Equiv.prodCongr_apply]
  rw [h0,h1]

/-- Actual strict protected raw rooted minimum uniqueness is
the original δF/Q-minimum theorem; this source pays the
geometric raw path transport, not the analytic uniqueness
premise. Same canonical full site tag array. -/
variable (strictUnique:∀y:Site M.val,rawSiteOK432 G U y→∀f:I→SU2,
    f r=1→(∀g:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) g)→f=rawRootedMin432 G U y)
variable (a:Site M.val→I×FrameOrder)
local notation "a'"=>actualOldRawTagArrayEquiv432 (actualOldSignedNativeOrientedStartEquiv432 cutC h)
  (fun _=>EA) a

theorem actualOldRawCanonicalSignedSelectedFrame432(y:Site M.val)(i:I):
    rawSelectedFrame432 G U a' (A y) (P i)=rawSelectedFrame432 G Uh a y i:=by
  have hh:=actualOldRawSelectedFrameMove432 G G Uh U y (A y) P O (fun _=>1)
    (actualOldRawCanonicalSignedRoot432 T p hp hinside hLift hcomplete hOddP h)
    (fun i j o=>by simp [actualOldRawCanonicalSignedPair432 T p hp hinside hLift hcomplete hOddL hCap hOddP cutC h δF δQ Cn U])
    (fun i o=>by simp [actualOldRawCanonicalSignedRootPath432 T p hp hinside hLift hcomplete hOddL hCap hOddP cutC h δF δQ Cn U])
    rfl (strictUnique (A y)) EA a a'
    (actualOldRawTagArrayReadMove432 _ _ a y)
    (fun k i=>by simp [actualOldRawCanonicalSignedAxial432 T p hp hinside hLift hcomplete hOddL hCap hOddP cutC h δF δQ Cn U]) i
  simpa using hh

end
end Step17Source.Occupied.Marked
