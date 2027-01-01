import ActualOccupiedInstructionPhysicalOwnerMask432

/-! Construct cycle allocation from the ACTUAL observed component
mask, not an arbitrary allocation. No/single observed owner uses
whole original cycle law. Multi-owner case has an actual absent
slot by adjacency, rotate there and delete precisely absent tail
slots. All retained nonempty leaves belong to their true owner.
Every original observed position is recovered in that exact owner
leaf at its actual original cyclic coordinate. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairColorWord851
open scoped BigOperators
variable {C:Type}[Fintype C][DecidableEq C]

/-- Unused positions have none; adjacent observed letters from actual
bounded displacement cycle cannot have different owner. -/
def ActualMaskAdjacent {q:ℕ}(mask:Fin(q+1)→Option C):Prop:=
  ∀i c d,mask i=some c→mask (i+1)=some d→c=d

theorem actualAllObservedSameOwner {q:ℕ}(mask:Fin(q+1)→Option C)
    (hAdj:ActualMaskAdjacent mask)(hFull:∀i,mask i≠none):
    ∃c:C,∀i,mask i=some c:=by
  have hSome:∀i:Fin(q+1),∃c:C,mask i=some c:=by
    intro i
    cases h:mask i with
    | none=>exact False.elim (hFull i h)
    | some c=>exact ⟨c,h⟩
  obtain ⟨c,hc⟩:=hSome 0
  refine ⟨c,?_⟩
  intro i
  induction h:i.val using Nat.strong_induction_on generalizing i with
  | h j ih=>
    by_cases hz:j=0
    · have he:i=0:=Fin.ext (h.trans hz)
      simpa [he] using hc
    · let k:Fin(q+1):=⟨j-1,by omega⟩
      have hk:mask k=some c:=ih _ (by omega) k rfl
      obtain ⟨d,hd⟩:=hSome i
      have he:k+1=i:=by
        apply Fin.ext
        simp [k,Fin.val_add,Nat.mod_eq_of_lt (show j-1+1<q+1 by omega)]
        omega
      have hcd:c=d:=hAdj k c d hk (he.symm ▸ hd)
      simpa [hcd] using hd

def actualTailMask {q:ℕ}(mask:Fin(q+1)→Option C)(g:Fin(q+1))(i:Fin q):Option C:=
  mask (i.succ+g)

theorem actualTailMaskAdjacent {q:ℕ}(mask:Fin(q+1)→Option C)
    (hAdj:ActualMaskAdjacent mask)(g:Fin(q+1)):
    ∀x y:Fin q,x.val+1=y.val→∀c d,
      actualTailMask mask g x=some c→actualTailMask mask g y=some d→c=d:=by
  intro x y hxy c d hx hy
  have he:x.succ+1=y.succ:=by
    apply Fin.ext
    have h:y.val+1<q+1:=y.succ.isLt
    simp [Fin.val_add,Nat.mod_eq_of_lt (show x.val+1+1<q+1 by omega)]
    omega
  have hz:x.succ+g+1=y.succ+g:=by
    rw [←he]
    ac_rfl
  exact hAdj (x.succ+g) c d hx (hz.symm ▸ hy)

structure ActualObservedCycleSplit {q:ℕ}(mask:Fin(q+1)→Option C) where
  gap:Fin(q+1)
  unobserved:mask gap=none
  tree:GapTree q
  exactCuts:∀j,j∈actualInstructionCutPositions tree↔actualTailMask mask gap j=none
  owner:actualInstructionLeafIndex tree→C
  exactOwner:∀i j,actualTailMask mask gap (actualInstructionLeafPosition tree i j)=some (owner i)

/-- Multi-owner actual mask supplies a real gap and exact cut tree.
Empty leaves may be assigned to any represented owner (their empty
word law is unit); only nonempty leaves carry observations. -/
theorem actualObservedCycleSplitExists {q:ℕ}(mask:Fin(q+1)→Option C)
    (hAdj:ActualMaskAdjacent mask)
    (hMulti:∃i j c d,mask i=some c∧mask j=some d∧c≠d):
    Nonempty (ActualObservedCycleSplit mask):=by
  classical
  obtain ⟨i0,j0,c0,d0,hi,hj,hne⟩:=hMulti
  have hgap:∃g,mask g=none:=by
    by_contra! hn
    obtain ⟨c,hc⟩:=actualAllObservedSameOwner mask hAdj hn
    have h1:c0=c:=Option.some.inj (hi.symm.trans (hc i0))
    have h2:d0=c:=Option.some.inj (hj.symm.trans (hc j0))
    exact hne (h1.trans h2.symm)
  obtain ⟨g,hg⟩:=hgap
  let cuts:Finset(Fin q):=Finset.univ.filter (fun i=>actualTailMask mask g i=none)
  obtain ⟨t,ht⟩:=actualInstructionCutTreeExists q cuts
  have hc:∀i,i∈actualInstructionCutPositions t↔actualTailMask mask g i=none:=by
    intro i
    rw [ht]
    simp [cuts]
  have hOwn:∀i:actualInstructionLeafIndex t,∃c:C,∀j,
      actualTailMask mask g (actualInstructionLeafPosition t i j)=some c:=by
    intro i
    by_cases hn:0<actualInstructionLeafLength t i
    · exact actualObservedLeafOneComponent (actualTailMask mask g) t hc
        (actualTailMaskAdjacent mask hAdj g) i hn
    · refine ⟨c0,?_⟩
      intro j
      exact False.elim (hn (Nat.zero_lt_of_lt j.isLt))
  exact ⟨⟨g,hg,t,hc,fun i=>Classical.choose (hOwn i),fun i=>Classical.choose_spec (hOwn i)⟩⟩

/-- Every observed physical cycle index i lies in the exact same owner
leaf after rotating at g, and the original word value is recovered
from that leaf coordinate. No discarded gap is inspected by a
component read. -/
theorem actualObservedCycleSplitRecovers {q:ℕ}(mask:Fin(q+1)→Option C)
    (s:ActualObservedCycleSplit mask)(i:Fin(q+1))(c:C)(hi:mask i=some c):
    ∃l:actualInstructionLeafIndex s.tree,∃j:Fin(actualInstructionLeafLength s.tree l),
      s.owner l=c∧∀w:Words(q+1),
        actualInstructionLeafEquiv s.tree
          (leafRead s.tree (Fin.tail (actualInstructionRotate s.gap.val w))) l j=w i:=by
  classical
  let z:Fin(q+1):=i-s.gap
  have hz:z≠0:=by
    intro he
    have h:i=s.gap:=sub_eq_zero.mp he
    rw [h,s.unobserved] at hi
    contradiction
  let t:Fin q:=⟨z.val-1,by
    have h:=z.isLt
    have hpos:0<z.val:=Nat.pos_of_ne_zero (fun h=>hz (Fin.ext h))
    omega⟩
  have ht:t.succ=z:=by
    apply Fin.ext
    have hp:0<z.val:=Nat.pos_of_ne_zero (fun h=>hz (Fin.ext h))
    dsimp [t]
    omega
  have hshift:t.succ+s.gap=i:=by rw [ht];exact sub_add_cancel _ _
  have hc:actualTailMask mask s.gap t=some c:=by unfold actualTailMask;rw [hshift];exact hi
  have hnot:t∉actualInstructionCutPositions s.tree:=by
    intro h
    have h0:actualTailMask mask s.gap t=none:=(s.exactCuts t).mp h
    rw [h0] at hc
    contradiction
  obtain ⟨l,j,hl⟩:=actualInstructionLeafCoversNotCut s.tree t hnot
  refine ⟨l,j,?_,?_⟩
  · have hr:=s.exactOwner l j
    rw [hl,hc] at hr
    exact (Option.some.inj hr).symm
  · intro w
    rw [actualInstructionLeafValue_atPosition,hl]
    change actualInstructionRotate s.gap.val w t.succ=w i
    rw [actualInstructionRotate_at]
    have he:(s.gap.val:Fin(q+1))=s.gap:=by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt s.gap.isLt]
    rw [he,hshift]

/-- Exact physical cycle allocation uses entire cyclic law for no/one
represented owner. Multi-owner case stores actual cut/witness from the
literal mask; no arbitrary user-supplied cut choice. -/
def actualCycleAllocationFromObserved {q:ℕ}(mask:Fin(q+1)→Option C)
    (hAdj:ActualMaskAdjacent mask):ActualCycleAllocation q C:=by
  classical
  exact if hMulti:∃i j c d,mask i=some c∧mask j=some d∧c≠d then
    let s:=Classical.choice (actualObservedCycleSplitExists mask hAdj hMulti)
    .split s.gap s.tree s.owner
  else if hAny:∃i c,mask i=some c then
    .single (Classical.choose (Classical.choose_spec hAny))
  else .empty

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualObservedCycleSplitExists
#print axioms Step17Source.Occupied.HardTwo.actualObservedCycleSplitRecovers
