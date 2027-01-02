import ActualIntrinsicAbsoluteLabelRepresentationJan02
import ActualIntrinsicCompatibleFamilyFirstRowsJan02

/-! Assemble the actual whole original absolute O/C assignment from
independently decoded local physical labels. The input/sender/target
identities are the original signed/list-tagged physical coordinates;
local source indices are rederived, never outside GB witnesses. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.MagneticGrid
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickGeneratedBase851 XuGap.ActualOriginalWickReassemblyJan02
noncomputable section
variable {N M:ℕ+}{Read L Site:Type}
 [DecidableEq L][DecidableEq Site]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (Slot M.val)][LinearOrder (SignedSlot (Slot M.val))]
local notation "Bs"=>Finset (SignedSlot (Slot N.val))
local notation "K0"=>ActualSlots (Slot N.val)
variable (W:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W).bank
local notation "CP"=>(actualOldResolvedPair432 N M W).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP

/-- Exact original old-before-C and within-list signed canonical
order comparison, independent of outside selected bases. Original
strict canonical physical key word theorem, same two-list order. -/
theorem actualIntrinsicAbsoluteKeyOrderTransportJan02(A C A' C':Bs)
    (i j:Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length)
    (i' j':Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A'.sort (·≤·)) (C'.sort (·≤·))).length)
    (hi:actualOldLaterInheritedThreeListKey432 A C i=actualOldLaterInheritedThreeListKey432 A' C' i')
    (hj:actualOldLaterInheritedThreeListKey432 A C j=actualOldLaterInheritedThreeListKey432 A' C' j')
    (hlt:i<j):i'<j':=by
  let L:=ActualStrictCanonicalFiberOrderJan02.word A C
  let L':=ActualStrictCanonicalFiberOrderJan02.word A' C'
  have hl:(actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length=L.length:=by
    rw [actualExplicitCanonicalOldWordOrderJan02]; simp [L]
  have hl':(actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A'.sort (·≤·)) (C'.sort (·≤·))).length=L'.length:=by
    rw [actualExplicitCanonicalOldWordOrderJan02]; simp [L']
  have he:(L.get (Fin.cast hl i))=(L'.get (Fin.cast hl' i')):=by
    apply Sum.inr_injective
    simpa [L,L',actualExplicitCanonicalOldWordOrderJan02,actualOldLaterInheritedThreeListKey432,
      actualOldThreeListKey,List.get_map] using hi
  have hf:(L.get (Fin.cast hl j))=(L'.get (Fin.cast hl' j')):=by
    apply Sum.inr_injective
    simpa [L,L',actualExplicitCanonicalOldWordOrderJan02,actualOldLaterInheritedThreeListKey432,
      actualOldThreeListKey,List.get_map] using hj
  exact ActualExplicitCanonicalKeyFilterReplayJan02.wordOrderTransport A C A' C'
    (Fin.cast hl i) (Fin.cast hl j) (Fin.cast hl' i') (Fin.cast hl' j') he hf hlt

variable (family:Finset L)(labels:L→List Label)
variable (hRaw:∀l,∀p∈labels l,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))
variable (hSend:∀l,∀p∈labels l,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels l,v.1=j)
variable (hUnique:∀l∈family,((labels l).map Sigma.fst).Nodup)
variable (site:K0→Site)(X:L→Finset Site)
variable (hPhysical:∀l∈family,∀p∈labels l,site p.1∈X l)
variable (hSep:∀l∈family,∀l'∈family,l≠l'→Disjoint (X l) (X l'))

def actualIntrinsicFamilyAbsoluteLabelsJan02:List Label:=family.toList.flatMap labels
local notation "all"=>actualIntrinsicFamilyAbsoluteLabelsJan02 W family labels

theorem actualIntrinsicFamilyAbsoluteRawJan02(p:Label)(hp:p∈all):
    ∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s):=by
  obtain ⟨l,hl,hp⟩:=List.mem_flatMap.mp hp
  exact hRaw l p hp

theorem actualIntrinsicFamilyAbsoluteSendJan02(p:Label)(hp:p∈all)(j:K0)(q:CP.Path p.1 j)
    (h:p.2=.inr (.inl ⟨j,q⟩)):∃v∈all,v.1=j:=by
  obtain ⟨l,hl,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨v,hv,he⟩:=hSend l p hp j q h
  exact ⟨v,List.mem_flatMap.mpr ⟨l,hl,hv⟩,he⟩

theorem actualIntrinsicFamilyAbsoluteInputNodupJan02:
    (all.map Sigma.fst).Nodup:=by
  classical
  unfold actualIntrinsicFamilyAbsoluteLabelsJan02
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro l hl
    exact hUnique l (Finset.mem_toList.mp hl)
  · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList family)
    intro l l' hl hl' hne
    apply List.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨p,hp,hk⟩:=List.mem_map.mp hk
    obtain ⟨p',hp',hk'⟩:=List.mem_map.mp hk'
    have h1:=hPhysical l (Finset.mem_toList.mp hl) p hp
    have h2:=hPhysical l' (Finset.mem_toList.mp hl') p' hp'
    rw [hk] at h1
    rw [hk'] at h2
    exact Finset.disjoint_left.mp (hSep l (Finset.mem_toList.mp hl) l' (Finset.mem_toList.mp hl') hne) h1 h2

local notation "Al" l=>actualExplicitAbsoluteIncomingSetJan02 OP CP (labels l)
local notation "Cl" l=>actualExplicitAbsoluteComparisonSetJan02 OP CP (labels l)
local notation "A"=>actualExplicitAbsoluteIncomingSetJan02 OP CP all
local notation "C"=>actualExplicitAbsoluteComparisonSetJan02 OP CP all
local notation "LK" l=>actualOldLaterInheritedThreeListKey432 (Al l) (Cl l)
local notation "GK"=>actualOldLaterInheritedThreeListKey432 A C
local notation "dl" l=>actualIntrinsicAbsoluteAssignmentJan02 W (labels l) (hRaw l) (hSend l)
local notation "dg"=>actualIntrinsicAbsoluteAssignmentJan02 W all
  (actualIntrinsicFamilyAbsoluteRawJan02 W family labels hRaw)
  (actualIntrinsicFamilyAbsoluteSendJan02 W family labels hSend)
local notation "loc" l i=>actualExplicitAbsoluteSlotLabelJan02 (LK l) OP CP (dl l) i
local notation "glob" i=>actualExplicitAbsoluteSlotLabelJan02 GK OP CP dg i

/-- Locate the original actual local source of each globally assembled
input slot using exact physical input label uniqueness. -/
theorem actualIntrinsicFamilyAbsoluteSlotReentryJan02(i:Fin _):
    ∃l∈family,∃u:Fin _,loc l u=glob i:=by
  have hi:=actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W all
    (actualIntrinsicFamilyAbsoluteRawJan02 W family labels hRaw)
    (actualIntrinsicFamilyAbsoluteSendJan02 W family labels hSend) i
  obtain ⟨l,hl,hi⟩:=List.mem_flatMap.mp hi
  obtain ⟨u,hu⟩:=actualIntrinsicAbsoluteOriginalLabelReentryJan02 W
    (labels l) (hRaw l) (hSend l) (hUnique l (Finset.mem_toList.mp hl)) (glob i) hi
  exact ⟨l,Finset.mem_toList.mp hl,u,hu⟩

theorem actualIntrinsicFamilyAbsoluteLocalToGlobalJan02(l:L)(hl:l∈family)(u:Fin _):
    ∃i,glob i=loc l u:=by
  apply actualIntrinsicAbsoluteOriginalLabelReentryJan02 W all
    (actualIntrinsicFamilyAbsoluteRawJan02 W family labels hRaw)
    (actualIntrinsicFamilyAbsoluteSendJan02 W family labels hSend)
    (actualIntrinsicFamilyAbsoluteInputNodupJan02 W family labels hUnique site X hPhysical hSep)
  exact List.mem_flatMap.mpr ⟨l,Finset.mem_toList.mpr hl,
    actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W (labels l) (hRaw l) (hSend l) u⟩

/-- Same ordered actual send endpoints belong to the same local
coefficient, because the accepted local source included every
genuine send target in its literal full absolute label list. -/
theorem actualIntrinsicFamilyAbsoluteSendReentryJan02(i j:Fin _)
    (hs:generatedSlotDecoration i (dg i)=.send j):
    ∃l∈family,∃u v:Fin _,loc l u=glob i∧loc l v=glob j∧
      generatedSlotDecoration u (dl l u)=.send v:=by
  classical
  obtain ⟨l,hl,u,hu⟩:=actualIntrinsicFamilyAbsoluteSlotReentryJan02 W family labels hRaw hSend hUnique i
  have hdec:actualExplicitAbsoluteDecorationJan02 OP CP (loc l u)=.send (GK j):=by
    rw [hu,actualExplicitAbsoluteDecorationExactJan02,hs]
    rfl
  have htarget:∃p∈labels l,p.1=GK j:=by
    let p:=loc l u
    have hp:p∈labels l:=actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W
      (labels l) (hRaw l) (hSend l) u
    rcases h:p.2 with a|⟨⟨k,q⟩|a⟩
    · simp [p,actualExplicitAbsoluteDecorationJan02,h] at hdec
    · have he:k=GK j:=by simpa [p,actualExplicitAbsoluteDecorationJan02,h] using hdec
      subst k
      exact hSend l p hp _ _ h
    · simp [p,actualExplicitAbsoluteDecorationJan02,h] at hdec
  obtain ⟨p,hp,he⟩:=htarget
  obtain ⟨v,hv⟩:=actualIntrinsicAbsoluteOriginalLabelReentryJan02 W
    (labels l) (hRaw l) (hSend l) (hUnique l hl) p hp
  have hpG:p∈all:=List.mem_flatMap.mpr ⟨l,Finset.mem_toList.mpr hl,hp⟩
  have hjMem:=actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W all
    (actualIntrinsicFamilyAbsoluteRawJan02 W family labels hRaw)
    (actualIntrinsicFamilyAbsoluteSendJan02 W family labels hSend) j
  have hpj:p=glob j:=
    actualIntrinsicAbsoluteOriginalLabelUniqueJan02 W all
      (actualIntrinsicFamilyAbsoluteInputNodupJan02 W family labels hUnique site X hPhysical hSep)
      p (glob j) hpG hjMem he
  have hv':loc l v=glob j:=hv.trans hpj
  have hkey:LK l v=GK j:=congrArg Sigma.fst hv'
  rw [actualExplicitAbsoluteDecorationExactJan02,←hkey] at hdec
  have hs':generatedSlotDecoration u (dl l u)=.send v:=
    actualExplicitPhysicalDecorationMapInjectiveJan02 (LK l)
      (by simpa [actualExplicitPhysicalDecorationMapJan02] using hdec)
  exact ⟨l,hl,u,v,hu,hv',hs'⟩

variable (hMatch:∀l∈family,actualOldProvenancePhysicalMatch432 W (Al l) (Cl l) (dl l))

/-- Actual local generated record supplies the four exact original
directed matching facts. This is its own canonical reconstructed
assignment, never an independent global p:GB witness. -/
theorem actualIntrinsicFamilyLocalSendFactsJan02(l:L)(hl:l∈family):
    (∀i j,generatedSlotDecoration i (dl l i)=.send j→i<j)∧
    (∀i j,generatedSlotDecoration i (dl l i)=.send j→
      generatedSlotDecoration j (dl l j)=.accept)∧
    (∀i k j,generatedSlotDecoration i (dl l i)=.send j→
      generatedSlotDecoration k (dl l k)=.send j→i=k)∧
    (∀j,generatedSlotDecoration j (dl l j)=.accept→
      ∃i,generatedSlotDecoration i (dl l i)=.send j):=by
  obtain ⟨t,ht,hm⟩:=hMatch l hl
  exact actualGeneratedMatchSendFactsJan02 (dl l) t ht hm

/-- Genuine assembled physical matching on the original global
canonical two-list assignment. All four directed facts come directly
from the successful local physical source and true support disjointness.
The original strict matching converse creates the actual original
ordered Wick record on these same global numbered slots. -/
theorem actualIntrinsicFamilyGlobalPhysicalMatchJan02:
    actualOldProvenancePhysicalMatch432 W A C dg:=by
  classical
  apply ExistsUnique.exists
  apply actualGeneratedMatchFromSendFactsJan02 dg
  · intro i j hs
    obtain ⟨l,hl,u,v,hu,hv,hs'⟩:=actualIntrinsicFamilyAbsoluteSendReentryJan02 W family labels
      hRaw hSend hUnique site X hPhysical hSep i j hs
    exact actualIntrinsicAbsoluteKeyOrderTransportJan02 (Al l) (Cl l) A C u v i j
      (congrArg Sigma.fst hu) (congrArg Sigma.fst hv)
      ((actualIntrinsicFamilyLocalSendFactsJan02 W family labels hRaw hSend hMatch l hl).1 u v hs')
  · intro i j hs
    obtain ⟨l,hl,u,v,hu,hv,hs'⟩:=actualIntrinsicFamilyAbsoluteSendReentryJan02 W family labels
      hRaw hSend hUnique site X hPhysical hSep i j hs
    have ha:generatedSlotDecoration v (dl l v)=.accept:=
      (actualIntrinsicFamilyLocalSendFactsJan02 W family labels hRaw hSend hMatch l hl).2.1 u v hs'
    have he:=congrArg (actualExplicitAbsoluteDecorationJan02 OP CP) hv
    rw [actualExplicitAbsoluteDecorationExactJan02,actualExplicitAbsoluteDecorationExactJan02,ha] at he
    exact actualExplicitPhysicalDecorationMapInjectiveJan02 GK
      (by simpa [actualExplicitPhysicalDecorationMapJan02] using he.symm)
  · intro i k j hi hk
    obtain ⟨l,hl,u,v,hu,hv,hs⟩:=actualIntrinsicFamilyAbsoluteSendReentryJan02 W family labels
      hRaw hSend hUnique site X hPhysical hSep i j hi
    obtain ⟨l',hl',u',v',hu',hv',hs'⟩:=actualIntrinsicFamilyAbsoluteSendReentryJan02 W family labels
      hRaw hSend hUnique site X hPhysical hSep k j hk
    have hlEq:l=l':=by
      by_contra hne
      have h1:=hPhysical l hl (loc l v) (actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W
        (labels l) (hRaw l) (hSend l) v)
      have h2:=hPhysical l' hl' (loc l' v') (actualIntrinsicAbsoluteOriginalLabelAtMemJan02 W
        (labels l') (hRaw l') (hSend l') v')
      rw [hv] at h1
      rw [hv'] at h2
      exact Finset.disjoint_left.mp (hSep l hl l' hl' hne) h1 h2
    subst l'
    have hvEq:v=v':=(LK l).injective (congrArg Sigma.fst (hv.trans hv'.symm))
    subst v'
    have huEq:u=u':=(actualIntrinsicFamilyLocalSendFactsJan02 W family labels hRaw hSend hMatch l hl).2.2.1
      u u' v hs hs'
    subst u'
    exact GK.injective (congrArg Sigma.fst (hu.symm.trans hu'))
  · intro j hj
    obtain ⟨l,hl,v,hv⟩:=actualIntrinsicFamilyAbsoluteSlotReentryJan02 W family labels hRaw hSend hUnique j
    have he:=congrArg (actualExplicitAbsoluteDecorationJan02 OP CP) hv
    rw [actualExplicitAbsoluteDecorationExactJan02,actualExplicitAbsoluteDecorationExactJan02,hj] at he
    have ha:generatedSlotDecoration v (dl l v)=.accept:=
      actualExplicitPhysicalDecorationMapInjectiveJan02 (LK l)
        (by simpa [actualExplicitPhysicalDecorationMapJan02] using he)
    obtain ⟨u,hu⟩:=(actualIntrinsicFamilyLocalSendFactsJan02 W family labels hRaw hSend hMatch l hl).2.2.2 v ha
    obtain ⟨i,hi⟩:=actualIntrinsicFamilyAbsoluteLocalToGlobalJan02 W family labels hRaw hSend hUnique
      site X hPhysical hSep l hl u
    refine ⟨i,?_⟩
    have hdec:=congrArg (actualExplicitAbsoluteDecorationJan02 OP CP) hi
    rw [actualExplicitAbsoluteDecorationExactJan02,actualExplicitAbsoluteDecorationExactJan02,hu] at hdec
    have he':LK l v=GK j:=congrArg Sigma.fst hv
    rw [actualExplicitPhysicalDecorationMapJan02,he'] at hdec
    exact actualExplicitPhysicalDecorationMapInjectiveJan02 GK
      (by simpa [actualExplicitPhysicalDecorationMapJan02] using hdec)


end
end Step17Source.Occupied.Marked
