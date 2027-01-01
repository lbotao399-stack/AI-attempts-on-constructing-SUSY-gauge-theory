import ActualOldNativeRawLocalTreePrefixEndpoint432
/-! Literal forest structure: each noncenter site's last canonical
read is its unique incoming edge, and every original tree-mask link
arises as such a last read. Rank is the exact canonical path length. -/
noncomputable section
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option maxRecDepth 5000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder)
local notation "R" => actualOldNativeRawLocalTreeRoute432 step.L tag
local notation "C" => actualOldNativeCenteredRoot432 step.L step.hL hn
local notation "Mask" => actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag
abbrev RawLocalNoncenter432:Type:={x:Site N.val // R x≠[]}
def actualOldRawLocalTreeLastRead432(x:RawLocalNoncenter432 (N:=N) step tag):Link N.val:=
  stepStoredLink (endSigned (C x.1) (R x.1).dropLast) ((R x.1).getLast x.2)

theorem actualOldRawLocalTreeLastReadOfAppend432(x:RawLocalNoncenter432 (N:=N) step tag)(p:List Step)(s:Step)
    (h:R x.1=p++[s]):
    actualOldRawLocalTreeLastRead432 step hn tag x=stepStoredLink (endSigned (C x.1) p) s:=by
  unfold actualOldRawLocalTreeLastRead432
  simp [h,List.getLast_append_singleton]

theorem actualOldRawLocalTreeLastReadMask432(x:RawLocalNoncenter432 (N:=N) step tag):
    Mask (actualOldRawLocalTreeLastRead432 step hn tag x)=true:=by
  classical
  let p:=(R x.1).dropLast
  let s:=(R x.1).getLast x.2
  have h:R x.1=p++[s]:=(List.dropLast_append_getLast x.2).symm
  rw [actualOldRawLocalTreeLastReadOfAppend432 step hn tag x p s h]
  simp only [actualOldNativeRawLocalTreeMask432,decide_eq_true_eq]
  refine ⟨x.1,?_⟩
  rw [h,routeReads_append]
  simp [actualRouteReads]

theorem actualOldRawLocalTreeLastReadRank432(x:RawLocalNoncenter432 (N:=N) step tag):
    let e:=actualOldRawLocalTreeLastRead432 step hn tag x
    (x.1=e.1 ∧ (R e.1).length=(R (advance e.1 e.2)).length+1)∨
    (x.1=advance e.1 e.2 ∧ (R (advance e.1 e.2)).length=(R e.1).length+1):=by
  dsimp
  let p:=(R x.1).dropLast
  let s:=(R x.1).getLast x.2
  let u:=endSigned (C x.1) p
  have h:R x.1=p++[s]:=(List.dropLast_append_getLast x.2).symm
  have hu:R u=p:=actualOldRawLocalPrefixCanonicalRoute432 step hn tag x.1 p [s] h
  have hx:=actualOldNativeRawLocalTreeRouteEnd432 step.L step.hL hn tag x.1
  rw [h,endSigned_append] at hx
  change endSigned u [s]=x.1 at hx
  simp only [endSigned] at hx
  have he:=actualOldRawLocalTreeLastReadOfAppend432 step hn tag x p s h
  change actualOldRawLocalTreeLastRead432 step hn tag x=stepStoredLink u s at he
  have hlen:(R x.1).length=p.length+1:=by rw [h];simp
  rw [he]
  cases hs:s with
  | inl j=>
    right
    simp only [stepStoredLink]
    have hxe:advance u j=x.1:=by
      simpa [hs,stepEnd] using hx
    exact ⟨hxe.symm,by rw [hxe,hu,hlen]⟩
  | inr j=>
    left
    simp only [stepStoredLink,advance_retreat]
    have hxe:retreat u j=x.1:=by
      simpa [hs,stepEnd] using hx
    exact ⟨hxe.symm,by rw [hxe,hu,hlen]⟩

theorem actualOldRawLocalTreeLastReadInjective432:
    Function.Injective (actualOldRawLocalTreeLastRead432 step hn tag):=by
  intro x y h
  apply Subtype.ext
  have hx:=actualOldRawLocalTreeLastReadRank432 step hn tag x
  have hy:=actualOldRawLocalTreeLastReadRank432 step hn tag y
  dsimp at hx hy
  rw [h] at hx
  rcases hx with ⟨hx,hrx⟩|⟨hx,hrx⟩ <;>
    rcases hy with ⟨hy,hry⟩|⟨hy,hry⟩
  · exact hx.trans hy.symm
  · omega
  · omega
  · exact hx.trans hy.symm

theorem actualOldRawLocalTreeLastReadSurj432(e:Link N.val)(he:Mask e=true):
    ∃x:RawLocalNoncenter432 (N:=N) step tag,actualOldRawLocalTreeLastRead432 step hn tag x=e:=by
  classical
  have hm:∃x:Site N.val,e∈actualRouteReads (C x) (R x):=by
    simp only [actualOldNativeRawLocalTreeMask432,decide_eq_true_eq] at he
    exact he
  obtain ⟨x,hx⟩:=hm
  obtain ⟨p,s,q,hshape,hread⟩:=actualOldRawLocalStoredRouteReadSplit432 (C x) (R x) e hx
  have hshape':R x=(p++[s])++q:=by simpa [List.append_assoc] using hshape
  let y:=endSigned (C x) (p++[s])
  have hy:R y=p++[s]:=actualOldRawLocalPrefixCanonicalRoute432 step hn tag x (p++[s]) q hshape'
  have hC:C y=C x:=actualOldRawLocalPrefixRoot432 step hn tag x (p++[s]) q hshape'
  have hne:R y≠[]:=by
    intro hh
    have hbad:=hy.symm.trans hh
    simp at hbad
  let z:RawLocalNoncenter432 (N:=N) step tag:=⟨y,hne⟩
  have hz:actualOldRawLocalTreeLastRead432 step hn tag z=stepStoredLink (endSigned (C y) p) s:=
    actualOldRawLocalTreeLastReadOfAppend432 step hn tag z p s hy
  have heq:stepStoredLink (endSigned (C y) p) s=e:=by
    rw [hC]
    exact hread.symm
  exact ⟨z,hz.trans heq⟩

def actualOldRawLocalTreeLastReadEquiv432:
    RawLocalNoncenter432 (N:=N) step tag≃{e:Link N.val // Mask e=true}:=
  Equiv.ofBijective (fun x=>⟨actualOldRawLocalTreeLastRead432 step hn tag x,
    actualOldRawLocalTreeLastReadMask432 step hn tag x⟩)
    ⟨fun _ _ h=>actualOldRawLocalTreeLastReadInjective432 step hn tag (congrArg Subtype.val h),
      fun e=>by obtain ⟨x,hx⟩:=actualOldRawLocalTreeLastReadSurj432 step hn tag e.1 e.2
                exact ⟨x,Subtype.ext hx⟩⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeLastReadEquiv432
