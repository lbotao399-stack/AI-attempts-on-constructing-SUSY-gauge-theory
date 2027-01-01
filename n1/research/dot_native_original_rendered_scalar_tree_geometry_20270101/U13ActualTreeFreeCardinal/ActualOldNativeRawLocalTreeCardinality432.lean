import ActualOldNativeRawLocalTreeLastRead432
/-! Exact physical cardinality of the arbitrary-L local original
forest and its complement, not a numerical fit or chosen tree count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder)
local notation "R" => actualOldNativeRawLocalTreeRoute432 step.L tag
local notation "C" => actualOldNativeCenteredRoot432 step.L step.hL hn
local notation "Mask" => actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag

theorem actualOldRawLocalTreeEmptyIffCentered432(x:Site N.val):
    R x=[]↔C x=x:=by
  constructor
  · intro h
    have he:=actualOldNativeRawLocalTreeRouteEnd432 step.L step.hL hn tag x
    rw [h] at he
    exact he
  · intro h
    have hP:=actualOldRawLocalPrefixCanonicalRoute432 step hn tag x [] (R x) rfl
    change R (C x)=[] at hP
    rwa [h] at hP

def actualOldRawLocalTreeCenterEquiv432:
    {x:Site N.val // ¬R x≠[]}≃Site M.val where
  toFun x:=physicalParent step.L x.1
  invFun y:=⟨fineCenter step.L step.hL hn y,by
    have he:C (fineCenter step.L step.hL hn y)=fineCenter step.L step.hL hn y:=by
      unfold actualOldNativeCenteredRoot432
      rw [fineCenterParent]
    exact not_not_intro ((actualOldRawLocalTreeEmptyIffCentered432 step hn tag _).2 he)⟩
  left_inv x:=by
    apply Subtype.ext
    exact (actualOldRawLocalTreeEmptyIffCentered432 step hn tag x.1).1 (Classical.not_not.mp x.2)
  right_inv y:=fineCenterParent step.L step.hL hn y

local instance : Fintype (RawLocalNoncenter432 (N:=N) step tag):=Fintype.ofFinite _
local instance : Fintype {x:Site N.val // ¬R x≠[]}:=Fintype.ofFinite _
local instance : Fintype {e:Link N.val // Mask e=true}:=Fintype.ofFinite _
local instance : Fintype {e:Link N.val // ¬Mask e=true}:=Fintype.ofFinite _

private theorem physicalSiteCard(n:ℕ):Fintype.card (Site n)=n^4:=by
  simp [Site]
  ring

private theorem physicalLinkCard(n:ℕ):Fintype.card (Link n)=4*n^4:=by
  simp [Link,physicalSiteCard]
  ring

theorem actualOldRawLocalTreeCardinality432:
    Fintype.card {e:Link N.val // Mask e=true}+M.val^4=N.val^4:=by
  classical
  have hA:=Fintype.card_congr (actualOldRawLocalTreeLastReadEquiv432 step hn tag)
  have hB:=Fintype.card_congr (actualOldRawLocalTreeCenterEquiv432 step hn tag)
  have hC:=Fintype.card_congr (Equiv.sumCompl (fun x:Site N.val=>R x≠[]))
  rw [Fintype.card_sum,physicalSiteCard] at hC
  change Fintype.card (RawLocalNoncenter432 (N:=N) step tag)+Fintype.card {x:Site N.val // ¬R x≠[]}=N.val^4 at hC
  rw [hA,hB,physicalSiteCard] at hC
  exact hC

theorem actualOldRawLocalFreeCardinality432:
    Fintype.card {e:Link N.val // ¬Mask e=true}=3*N.val^4+M.val^4:=by
  classical
  have hT:=actualOldRawLocalTreeCardinality432 step hn tag
  have hC:=Fintype.card_congr (Equiv.sumCompl (fun e:Link N.val=>Mask e=true))
  rw [Fintype.card_sum,physicalLinkCard] at hC
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeCardinality432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalFreeCardinality432
