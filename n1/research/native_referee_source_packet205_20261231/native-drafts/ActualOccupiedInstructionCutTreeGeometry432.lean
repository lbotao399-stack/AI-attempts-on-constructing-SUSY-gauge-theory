import ActualOccupiedInstructionGroupedLeafLaw432
import OriginalActualRepairCyclicColor851

/-! Actual open-word cut tree from literal unobserved positions,
rather than an arbitrary independent run list. CutTree/GapTree
deletes only its exact gap slots; its flattened leaf positions are
the complement and each leaf is one contiguous observed interval.
For cyclic word first rotate at a real unobserved slot (strict Crotate)
then apply this open-word construction. Full observed single component
uses whole original cyclic law. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairColorWord851
open scoped BigOperators

def actualInstructionLeafPosition : {q:ℕ}→(t:GapTree q)→
    (i:actualInstructionLeafIndex t)→Fin(actualInstructionLeafLength t i)→Fin q
  | _,.leaf _,_,j=>j
  | _,.join m n a _,.inl i,j=>Fin.castAdd (n+1) (actualInstructionLeafPosition a i j)
  | _,.join m n _ b,.inr i,j=>Fin.natAdd m ((actualInstructionLeafPosition b i j).succ)

/-- Every retained run is contiguous in the exact original word. -/
theorem actualInstructionLeafPosition_affine {q:ℕ}(t:GapTree q)
    (i:actualInstructionLeafIndex t):
    ∃start:ℕ,∀j:Fin(actualInstructionLeafLength t i),
      (actualInstructionLeafPosition t i j).val=start+j.val:=by
  induction t with
  | leaf n=>exact ⟨0,fun _=>by simp [actualInstructionLeafPosition]⟩
  | join m n a b ha hb=>
    cases i with
    | inl i=>
      obtain ⟨s,hs⟩:=ha i
      exact ⟨s,fun j=>by simpa [actualInstructionLeafPosition] using hs j⟩
    | inr i=>
      obtain ⟨s,hs⟩:=hb i
      refine ⟨m+1+s,fun j=>?_⟩
      simp [actualInstructionLeafPosition]
      rw [hs j]
      omega

/-- Exact leaf read equals original word restricted to its original
positions, not a new word eval. -/
theorem actualInstructionLeafValue_atPosition {q:ℕ}(t:GapTree q)(w:Words q)
    (i:actualInstructionLeafIndex t)(j:Fin(actualInstructionLeafLength t i)):
    actualInstructionLeafEquiv t (leafRead t w) i j=w (actualInstructionLeafPosition t i j):=by
  induction t with
  | leaf=>rfl
  | join m n a b ha hb=>
    cases i with
    | inl i=>simpa [actualInstructionLeafEquiv,leafRead,actualInstructionLeafPosition,
        gapWordEquiv,appendWordEquiv] using ha ((gapWordEquiv m n).symm w).1 i j
    | inr i=>simpa [actualInstructionLeafEquiv,leafRead,actualInstructionLeafPosition,
        gapWordEquiv,appendWordEquiv] using hb ((gapWordEquiv m n).symm w).2.2 i j

/-- Exact finite set of deleted slots of the actual positional gap tree. -/
def actualInstructionCutPositions : {q:ℕ}→GapTree q→Finset (Fin q)
  | _,.leaf _=>∅
  | _,.join m n a b=>
    ((actualInstructionCutPositions a).image (Fin.castAdd (n+1)))∪
      ({⟨m,by omega⟩}∪((actualInstructionCutPositions b).image (fun j=>Fin.natAdd m j.succ)))

theorem actualInstructionCutPositions_cast {q q':ℕ}(h:q=q')(t:GapTree q):
    actualInstructionCutPositions (h ▸ t)=
      (actualInstructionCutPositions t).image (Fin.cast h):=by
  cases h
  simp

/-- Every true leaf position is an observed (non-deleted) position. -/
theorem actualInstructionLeafNotCut {q:ℕ}(t:GapTree q)
    (i:actualInstructionLeafIndex t)(j:Fin(actualInstructionLeafLength t i)):
    actualInstructionLeafPosition t i j∉actualInstructionCutPositions t:=by
  induction t with
  | leaf=>simp [actualInstructionCutPositions]
  | join m n a b ha hb=>
    cases i with
    | inl i=>
      intro h
      simp only [actualInstructionLeafPosition,actualInstructionCutPositions,
        Finset.mem_union,Finset.mem_singleton,Finset.mem_image] at h
      rcases h with ⟨u,hu,he⟩|he|⟨u,hu,he⟩
      · have he':u=actualInstructionLeafPosition a i j:=by
          apply Fin.ext
          exact congrArg Fin.val he
        exact ha i j (he' ▸ hu)
      · have hv:=congrArg Fin.val he
        have hh: (actualInstructionLeafPosition a i j).val<m:=(actualInstructionLeafPosition a i j).isLt
        simp at hv
        omega
      · have hv:=congrArg Fin.val he
        have hh: (actualInstructionLeafPosition a i j).val<m:=(actualInstructionLeafPosition a i j).isLt
        simp at hv
        omega
    | inr i=>
      intro h
      simp only [actualInstructionLeafPosition,actualInstructionCutPositions,
        Finset.mem_union,Finset.mem_singleton,Finset.mem_image] at h
      rcases h with ⟨u,hu,he⟩|he|⟨u,hu,he⟩
      · have hv:=congrArg Fin.val he
        have hh:=u.isLt
        simp at hv
        omega
      · have hv:=congrArg Fin.val he
        simp at hv
        omega
      · have he':u=actualInstructionLeafPosition b i j:=by
          apply Fin.ext
          have hv:=congrArg Fin.val he
          simp at hv
          omega
        exact hb i j (he' ▸ hu)

/-- Every non-deleted position belongs to a genuine retained leaf.
No observed position gets lost by choosing the cut tree. -/
theorem actualInstructionLeafCoversNotCut {q:ℕ}(t:GapTree q)(x:Fin q)
    (hx:x∉actualInstructionCutPositions t):
    ∃i:actualInstructionLeafIndex t,∃j:Fin(actualInstructionLeafLength t i),
      actualInstructionLeafPosition t i j=x:=by
  induction t with
  | leaf n=>exact ⟨(),x,rfl⟩
  | join m n a b ha hb=>
    by_cases hl:x.val<m
    · let y:Fin m:=⟨x.val,hl⟩
      have he:Fin.castAdd (n+1) y=x:=Fin.ext rfl
      have hy:y∉actualInstructionCutPositions a:=by
        intro h
        exact hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,h,he⟩))
      obtain ⟨i,j,hij⟩:=ha y hy
      exact ⟨.inl i,j,by change Fin.castAdd (n+1) (actualInstructionLeafPosition a i j)=x;rw [hij,he]⟩
    · have hn:x.val≠m:=by
        intro h
        apply hx
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext h)))
      let y:Fin n:=⟨x.val-m-1,by omega⟩
      have he:Fin.natAdd m y.succ=x:=by apply Fin.ext;dsimp [y];omega
      have hy:y∉actualInstructionCutPositions b:=by
        intro h
        exact hx (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,h,he⟩)))
      obtain ⟨i,j,hij⟩:=hb y hy
      exact ⟨.inr i,j,by change Fin.natAdd m (actualInstructionLeafPosition b i j).succ=x;rw [hij,he]⟩

/-- Given a literal finite open-word cut set, choose a cut tree with
precisely that set. Strong induction splits at one actual cut k;
left/right cut sets are literal preimages of the remaining cuts. -/
theorem actualInstructionCutTreeExists (q:ℕ)(cuts:Finset (Fin q)):
    ∃t:GapTree q,actualInstructionCutPositions t=cuts:=by
  classical
  induction q using Nat.strong_induction_on generalizing cuts with
  | h q ih=>
    by_cases hz:cuts=∅
    · exact ⟨.leaf q,hz.symm⟩
    · obtain ⟨k,hk⟩:=Finset.nonempty_iff_ne_empty.mpr hz
      let m:=k.val
      let n:=q-m-1
      have hm:m<q:=k.isLt
      have hn:n<q:=by dsimp [n]; omega
      have hq:m+(n+1)=q:=by dsimp [n]; omega
      let left:Finset (Fin m):=Finset.univ.filter (fun i=>Fin.cast hq (Fin.castAdd (n+1) i)∈cuts)
      let right:Finset (Fin n):=Finset.univ.filter (fun i=>Fin.cast hq (Fin.natAdd m i.succ)∈cuts)
      obtain ⟨a,ha⟩:=ih _ hm left
      obtain ⟨b,hb⟩:=ih _ hn right
      let t:GapTree q:=hq ▸ GapTree.join m n a b
      refine ⟨t,?_⟩
      ext i
      have ht:actualInstructionCutPositions t=
        (actualInstructionCutPositions (.join m n a b)).image (Fin.cast hq):=by
        exact actualInstructionCutPositions_cast hq (.join m n a b)
      rw [ht,actualInstructionCutPositions,ha,hb]
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
        rcases Finset.mem_union.mp hj with hj|hj
        · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hj
          exact (Finset.mem_filter.mp hu).2
        · rcases Finset.mem_union.mp hj with hj|hj
          · have he:j=⟨m,by omega⟩:=Finset.mem_singleton.mp hj
            have hcast:Fin.cast hq j=k:=by apply Fin.ext;rw [he];rfl
            simpa [hcast] using hk
          · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hj
            exact (Finset.mem_filter.mp hu).2
      · intro hi
        by_cases hl:i.val<m
        · let u:Fin m:=⟨i.val,hl⟩
          have he:Fin.cast hq (Fin.castAdd (n+1) u)=i:=by apply Fin.ext;rfl
          exact Finset.mem_image.mpr ⟨Fin.castAdd (n+1) u,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hi⟩,rfl⟩),he⟩
        · by_cases hmid:i.val=m
          · let j:Fin (m+(n+1)):=⟨m,by omega⟩
            have he:Fin.cast hq j=i:=by apply Fin.ext; exact hmid.symm
            exact Finset.mem_image.mpr ⟨j,Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [j])),he⟩
          · let u:Fin n:=⟨i.val-m-1,by omega⟩
            have he:Fin.cast hq (Fin.natAdd m u.succ)=i:=by apply Fin.ext;dsimp [u];omega
            exact Finset.mem_image.mpr ⟨Fin.natAdd m u.succ,
              Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hi⟩,rfl⟩)),he⟩

/-- On a literal observed component mask, choose all absent positions
as cut slots (empty leaves allowed, whose law is unit). The no-cross
adjacent theorem supplies hAdjacent; each nonempty genuine leaf
then belongs to exactly one actual component. -/
theorem actualObservedLeafOneComponent {q:ℕ}{C:Type*}
    (mask:Fin q→Option C)(t:GapTree q)
    (hCuts:∀x:Fin q,x∈actualInstructionCutPositions t↔mask x=none)
    (hAdjacent:∀x y:Fin q,x.val+1=y.val→∀c d,
      mask x=some c→mask y=some d→c=d)
    (i:actualInstructionLeafIndex t)(hi:0<actualInstructionLeafLength t i):
    ∃c:C,∀j:Fin(actualInstructionLeafLength t i),
      mask (actualInstructionLeafPosition t i j)=some c:=by
  classical
  let j0:Fin(actualInstructionLeafLength t i):=⟨0,hi⟩
  have hl:∀j:Fin(actualInstructionLeafLength t i),∃c:C,
      mask (actualInstructionLeafPosition t i j)=some c:=by
    intro j
    cases he:mask (actualInstructionLeafPosition t i j) with
    | none=>exact False.elim (actualInstructionLeafNotCut t i j ((hCuts _).mpr he))
    | some c=>exact ⟨c,he⟩
  obtain ⟨c,hc⟩:=hl j0
  obtain ⟨a,ha⟩:=actualInstructionLeafPosition_affine t i
  refine ⟨c,?_⟩
  intro j
  induction h:j.val using Nat.strong_induction_on generalizing j with
  | h n ih=>
    by_cases hz:n=0
    · have he:j=j0:=Fin.ext (h.trans hz)
      simpa [he] using hc
    · let k:Fin(actualInstructionLeafLength t i):=⟨n-1,by omega⟩
      have hk:mask (actualInstructionLeafPosition t i k)=some c:=
        ih (n-1) (by omega) k rfl
      obtain ⟨d,hd⟩:=hl j
      have hadj:(actualInstructionLeafPosition t i k).val+1=
        (actualInstructionLeafPosition t i j).val:=by
        rw [ha k,ha j]
        dsimp [k]
        omega
      have he:c=d:=hAdjacent _ _ hadj c d hk hd
      simpa [he] using hd

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualInstructionLeafPosition_affine
#print axioms Step17Source.Occupied.HardTwo.actualInstructionLeafValue_atPosition
#print axioms Step17Source.Occupied.HardTwo.actualInstructionCutTreeExists
