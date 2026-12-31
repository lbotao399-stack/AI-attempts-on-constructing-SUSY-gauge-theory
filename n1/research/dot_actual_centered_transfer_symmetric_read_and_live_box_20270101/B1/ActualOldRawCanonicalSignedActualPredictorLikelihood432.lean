import ActualOldRawCanonicalSignedEligibilityGeometry432

/-! Direct actual canonical old whole raw tagged predictor and
moving-U likelihood under SAME physical signed group action.
The same original complete rectangle, actual canonical tag
alphabets and strict good frame uniqueness are used. No caller
numeric Q/eligibility/connector covariance. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeFaceSelectorBall851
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
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
local notation "G"=>actualOldRawCanonicalSmoothedGeometry432 T p hp hinside hLift hcomplete hOddL hCap δF δQ Cn
local notation "P"=>actualOldSignedRawPatchMemberEquiv432 T p hp hinside hLift hcomplete h
local notation "O"=>actualOldSignedFrameOrderEquiv432 h
local notation "EA"=>actualOldSignedRawSiteTagPairEquiv432 T p hp hinside hLift hcomplete h
local notation "EB"=>actualOldSignedSmoothedOffsetEquiv432 step.L h.1 h.2 step.J
local notation "ED"=>actualOldSignedCenteredDrawEquiv432 step.L h.1 h.2 step.J
local notation "Ac"=>actualOldSignedNativeOrientedStart432 cutC h
local notation "E"=>actualOldOrdinarySignedNativeStored432 cutC h
local notation "r"=>(T.sites actualFirstIdentityChannel432).r0
variable (U:Config N.val)
local notation "Uh"=>actualOldOrdinarySignedNativeField432 N cutF U h
variable (strictUnique:∀y:Site M.val,rawSiteOK432 G U y→∀f:I→SU2,
    f r=1→(∀g:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) g)→f=rawRootedMin432 G U y)
variable (a:Site M.val→I×FrameOrder)(b:Link M.val→ActualOldSmoothedOffset432 step.L step.J)
local notation "a'"=>actualOldRawTagArrayEquiv432 (actualOldSignedNativeOrientedStartEquiv432 cutC h) (fun _=>EA) a
local notation "b'"=>actualOldRawTagArrayEquiv432 (actualOldSignedNativeStoredEquiv432 cutC h) (fun _=>EB) b

theorem actualOldRawCanonicalSignedSiteOK432(y:Site M.val):
    rawSiteOK432 G U (Ac y)↔rawSiteOK432 G Uh y:=
  actualOldRawSiteOKMove432 G G Uh U y (Ac y) P O (fun _=>1)
    (fun i j o=>by simp [actualOldRawCanonicalSignedPair432 T p hp hinside hLift hcomplete hOddL hCap hOddP
      cutC h δF δQ Cn U])
    (fun i o=>by simp [actualOldRawCanonicalSignedRootPath432 T p hp hinside hLift hcomplete hOddL hCap hOddP
      cutC h δF δQ Cn U]) rfl

theorem actualOldRawCanonicalSignedActualBondWeight432(e:Link M.val)(k:ActualOldSmoothedOffset432 step.L step.J):
    rawBondWeight432 G (E e) (EB k)=rawBondWeight432 G e k:=
  actualOldSignedCenteredSmoothingWeightMove432 step.L h.1 h.2 step.J step.hL k

theorem actualOldRawCanonicalSignedActualBondOK432(e:Link M.val):
    rawBondOK432 G U a' (E e)↔rawBondOK432 G Uh a e:=
  actualOldRawBondOKMove432 G G Uh U a a' e (E e) EB 1 1 (!h.2 e.2)
    (actualOldRawCanonicalSignedConnector432 T p hp hinside hLift hcomplete hOddL hCap hOddP
      cutC h δF δQ Cn U strictUnique a e)
    (actualOldRawCanonicalSignedActualBondWeight432 T p hp hinside hLift hcomplete hOddL hCap h δF δQ Cn e)
    hδ hδ rfl

theorem actualOldRawCanonicalSignedActualQ432:
    rawPredictor432 G Uh a b hδ=
      actualOldOrdinarySignedNativeField432 M cutC (rawPredictor432 G U a' b' hδ) h:=by
  funext e
  have he:=actualOldRawSelectedBondMove432 G G Uh U a a' b b' e (E e) EB 1 1 (!h.2 e.2)
    (actualOldRawCanonicalSignedConnector432 T p hp hinside hLift hcomplete hOddL hCap hOddP
      cutC h δF δQ Cn U strictUnique a e)
    (actualOldRawCanonicalSignedActualBondWeight432 T p hp hinside hLift hcomplete hOddL hCap h δF δQ Cn e)
    hδ hδ rfl (actualOldRawTagArrayReadMove432 _ _ b e)
  unfold rawPredictor432
  rw [actualOldNativeSignedStoredValue432]
  by_cases hs:h.2 e.2
  · simpa [hs,actualOldRawConnectorMove432] using he.symm
  · have h0:=congrArg Inv.inv he
    simpa [hs,actualOldRawConnectorMove432] using h0.symm

theorem actualOldRawCanonicalSignedActualSiteLikelihood432(y:Site M.val):
    rawReverseLikelihood432 G U a' b' (toNativeSite (Ac y),none)=
      rawReverseLikelihood432 G Uh a b (toNativeSite y,none):=
  actualOldRawSiteLikelihoodMove432 G G Uh U a a' b b' y (Ac y) EA
    (actualOldRawCanonicalSignedSiteOK432 T p hp hinside hLift hcomplete hOddL hCap hOddP cutC h δF δQ Cn U y)
    (actualOldRawCanonicalSiteEligible432 T p hp hinside hLift hcomplete hOddL hCap hOddP cutC h δF δQ Cn U y)
    (actualOldRawTagArrayReadMove432 _ _ a y)

theorem actualOldRawCanonicalSignedActualBondLikelihood432(e:Link M.val):
    rawReverseLikelihood432 G U a' b' (toNativeSite (E e).1,some (E e).2)=
      rawReverseLikelihood432 G Uh a b (toNativeSite e.1,some e.2):=
  actualOldRawBondLikelihoodMove432 G G Uh U a a' b b' e (E e) EB ED
    (actualOldRawCanonicalSignedActualBondOK432 T p hp hinside hLift hcomplete hOddL hCap hOddP
      cutC h δF δQ Cn hδ U strictUnique a e)
    (actualOldSignedCenteredBoxDecodeMove432 step.L h.1 h.2 step.J step.hL)
    (actualOldRawTagArrayReadMove432 _ _ b e)

end
end Step17Source.Occupied.Marked
