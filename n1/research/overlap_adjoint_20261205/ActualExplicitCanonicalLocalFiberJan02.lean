import ActualExplicitAbsoluteAssignmentLabelsJan02
import ActualOldLaterInheritedMarkAssignedStep432
import ActualExplicitGlobalComponentSignatureJan02
import ActualStrictCanonicalFiberOrderJan02

/-! Exact canonical local physical fibers from absolute labels.
The global selected key is the literal original no-raw two-list
key. Both local canonical basis sets are formed from the actual
tagged label set. Source-only native replay pending. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read:Type}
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
local notation "K" A C=>actualOldLaterInheritedThreeListKey432 A C

/-- The true original old no-raw key has exactly the tagged
incoming/comparison physical slots in the respective two
sorted Finset bases. No use of card+card as a definitional
equality of its actual Fin length. -/
theorem actualExplicitCanonicalOldKeyRangeJan02(A C:Bs)(s:K0):
    s∈Set.range (K A C)↔
      (∃a∈A,s=.inr (.inl a))∨(∃c∈C,s=.inr (.inr c)):=by
  classical
  change (∃i:Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length,
    (actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).get i=s)↔_
  rw [←List.mem_iff_get]
  simp [actualOldThreeListWord,eq_comm]

/-- Any actual tag-labelled old input roster with no raw tags
has exactly the range of the local canonical two-list key
computed from its own incoming/comparison sets. -/
theorem actualExplicitCanonicalLocalKeyRangeJan02(ls:List Label)
    (hRaw:∀p∈ls,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))(s:K0):
    s∈Set.range (K (actualExplicitAbsoluteIncomingSetJan02 OP CP ls)
      (actualExplicitAbsoluteComparisonSetJan02 OP CP ls))↔
      ∃p∈ls,p.1=s:=by
  rw [actualExplicitCanonicalOldKeyRangeJan02]
  constructor
  · rintro (⟨a,ha,rfl⟩|⟨c,hc,rfl⟩)
    · unfold actualExplicitAbsoluteIncomingSetJan02 at ha
      obtain ⟨p,hp,h⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp ha)
      refine ⟨p,hp,?_⟩
      rcases hh:p.1 with x|b|b <;> simp_all
    · unfold actualExplicitAbsoluteComparisonSetJan02 at hc
      obtain ⟨p,hp,h⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp hc)
      refine ⟨p,hp,?_⟩
      rcases hh:p.1 with x|b|b <;> simp_all
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨s,hs|hs⟩:=hRaw p hp
    · left
      refine ⟨s,?_,hs⟩
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p,hp,by simp [hs]⟩)
    · right
      refine ⟨s,?_,hs⟩
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p,hp,by simp [hs]⟩)

variable (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W A C)
variable (labels:List Label)
local notation "Al"=>actualExplicitAbsoluteIncomingSetJan02 OP CP labels
local notation "Cl"=>actualExplicitAbsoluteComparisonSetJan02 OP CP labels
local notation "GKey"=>K A C
local notation "LKey"=>K Al Cl
-- Actual label image receipt from the original complete physical
-- component membership. This is precisely what the master
-- projection below supplies, not numerical equality.
variable (hRestrict:∀l∈labels,∃i,actualExplicitAbsoluteSlotLabelJan02 GKey OP CP d i=l)
variable (hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))

/-- Inverse of the original global physical key at every
canonical local input index. It is unique by injectivity. -/
def actualExplicitCanonicalLocalFiberEmbeddingJan02:
    Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val)) (Al.sort (·≤·)) (Cl.sort (·≤·))).length↪
    Fin (actualOldThreeListWord ([]:List (OldRawIndex N.val)) (A.sort (·≤·)) (C.sort (·≤·))).length:=by
  have hx:∀u,∃i,GKey i=LKey u:=by
    intro u
    obtain ⟨l,hl,he⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (LKey u)).mp ⟨u,rfl⟩
    obtain ⟨i,hi⟩:=hRestrict l hl
    exact ⟨i,(congrArg Sigma.fst hi).trans he⟩
  exact ⟨fun u=>Classical.choose (hx u),fun u v h=>LKey.injective
    ((Classical.choose_spec (hx u)).symm.trans ((congrArg GKey h).trans (Classical.choose_spec (hx v))))⟩

local notation "e"=>actualExplicitCanonicalLocalFiberEmbeddingJan02 W A C d labels hRestrict hRaw

theorem actualExplicitCanonicalLocalFiberKeyJan02:
    e.trans GKey=LKey:=by
  ext u
  exact Classical.choose_spec _

/-- The canonical local incoming/comparison bases are precisely
the physical subsets of the corresponding ORIGINAL bases,
not a reordering of the global Fin indices or a new slot.
Use the actual label membership and original key range. -/
theorem actualExplicitCanonicalLocalBasisFilterJan02:
    Al=A.filter (fun a=>∃l∈labels,l.1=.inr (.inl a))∧
    Cl=C.filter (fun c=>∃l∈labels,l.1=.inr (.inr c)):=by
  classical
  constructor
  · ext a
    constructor
    · intro ha
      have hk:(.inr (.inl a):K0)∈Set.range LKey:=
        (actualExplicitCanonicalOldKeyRangeJan02 Al Cl _).mpr (Or.inl ⟨a,ha,rfl⟩)
      obtain ⟨l,hl,he⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw _).mp hk
      obtain ⟨i,hi⟩:=hRestrict l hl
      have hg:(.inr (.inl a):K0)∈Set.range GKey:=⟨i,(congrArg Sigma.fst hi).trans he⟩
      have hA: a∈A:=by
        rcases (actualExplicitCanonicalOldKeyRangeJan02 A C _).mp hg with ⟨a',ha',he'⟩|⟨c,hc,he'⟩
        · simpa using (Sum.inl.inj (Sum.inr.inj he')) ▸ ha'
        · cases he'
      exact Finset.mem_filter.mpr ⟨hA,l,hl,he⟩
    · intro ha
      obtain ⟨_,l,hl,he⟩:=Finset.mem_filter.mp ha
      have hk: (.inr (.inl a):K0)∈Set.range LKey:=
        (actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw _).mpr ⟨l,hl,he⟩
      rcases (actualExplicitCanonicalOldKeyRangeJan02 Al Cl _).mp hk with ⟨a',ha',he'⟩|⟨c,hc,he'⟩
      · simpa using (Sum.inl.inj (Sum.inr.inj he')) ▸ ha'
      · cases he'
  · ext c
    constructor
    · intro hc
      have hk:(.inr (.inr c):K0)∈Set.range LKey:=
        (actualExplicitCanonicalOldKeyRangeJan02 Al Cl _).mpr (Or.inr ⟨c,hc,rfl⟩)
      obtain ⟨l,hl,he⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw _).mp hk
      obtain ⟨i,hi⟩:=hRestrict l hl
      have hg:(.inr (.inr c):K0)∈Set.range GKey:=⟨i,(congrArg Sigma.fst hi).trans he⟩
      have hC:c∈C:=by
        rcases (actualExplicitCanonicalOldKeyRangeJan02 A C _).mp hg with ⟨a,ha,he'⟩|⟨c',hc',he'⟩
        · cases he'
        · simpa using (Sum.inr.inj (Sum.inr.inj he')) ▸ hc'
      exact Finset.mem_filter.mpr ⟨hC,l,hl,he⟩
    · intro hc
      obtain ⟨_,l,hl,he⟩:=Finset.mem_filter.mp hc
      have hk:(.inr (.inr c):K0)∈Set.range LKey:=
        (actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw _).mpr ⟨l,hl,he⟩
      rcases (actualExplicitCanonicalOldKeyRangeJan02 Al Cl _).mp hk with ⟨a,ha,he'⟩|⟨c',hc',he'⟩
      · cases he'
      · simpa using (Sum.inr.inj (Sum.inr.inj he')) ▸ hc'

/-- The actual old raw-free input word is the literal tagged
strict two-list word embedded in the outer old Sum. -/
theorem actualExplicitCanonicalOldWordOrderJan02(a b:Bs):
    actualOldThreeListWord ([]:List (OldRawIndex N.val)) (a.sort (·≤·)) (b.sort (·≤·))=
      (ActualStrictCanonicalFiberOrderJan02.word a b).map Sum.inr:=by
  simp [actualOldThreeListWord,ActualStrictCanonicalFiberOrderJan02.word,List.map_append,List.map_map,Function.comp_def]

/-- Exact local fiber preserves original within-component
order. Transfer the strict sorted-filter leaf along the literal
old no-raw word embedding, with no Fin-card cast guessed. -/
theorem actualExplicitCanonicalLocalFiberOrderJan02:StrictMono e:=by
  classical
  let g:=actualOldThreeListWord ([]:List (OldRawIndex N.val)) (A.sort (·≤·)) (C.sort (·≤·))
  let l:=actualOldThreeListWord ([]:List (OldRawIndex N.val)) (Al.sort (·≤·)) (Cl.sort (·≤·))
  let G:=ActualStrictCanonicalFiberOrderJan02.word A C
  let L:=ActualStrictCanonicalFiberOrderJan02.word Al Cl
  have hg:g.length=G.length:=by simp [g,G,actualExplicitCanonicalOldWordOrderJan02]
  have hl:l.length=L.length:=by simp [l,L,actualExplicitCanonicalOldWordOrderJan02]
  let f:Fin L.length→Fin G.length:=fun i=>Fin.cast hg (e (Fin.cast hl.symm i))
  have hget:∀i,G.get (f i)=L.get i:=by
    intro i
    have hkey:=congrFun (congrArg DFunLike.coe
      (actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw)) (Fin.cast hl.symm i)
    apply Sum.inr_injective
    change Sum.inr (G.get (f i))=Sum.inr (L.get i)
    simpa [g,l,G,L,f,actualOldLaterInheritedThreeListKey432,actualOldThreeListKey,
      actualExplicitCanonicalOldWordOrderJan02] using hkey
  obtain ⟨ha,hc⟩:=actualExplicitCanonicalLocalBasisFilterJan02 W A C d labels hRestrict hRaw
  have hm:StrictMono f:=by
    apply ActualStrictCanonicalFiberOrderJan02.localPhysicalInverseStrictMono A C
      (fun a=>decide (∃l∈labels,l.1=.inr (.inl a)))
      (fun c=>decide (∃l∈labels,l.1=.inr (.inr c)))
    · simpa [L,ha,hc]
    · simpa [L,ha,hc] using hget
  intro u v huv
  have h:=hm (show Fin.cast hl u<Fin.cast hl v from huv)
  simpa [f] using h

/-- Every actual selected global send target lies in the
same physical label roster; this premise is paid by the
complete owner/site incidence on the true actual component. -/
variable (hSend:∀i j p,
    actualExplicitAbsoluteSlotLabelJan02 GKey OP CP d i∈labels→
    d i=.inr (.inl ⟨j,p⟩)→
    actualExplicitAbsoluteSlotLabelJan02 GKey OP CP d j∈labels)
theorem actualExplicitCanonicalLocalFiberClosedJan02:
    actualSelectedFiberClosedJan02 GKey e OP CP d:=by
  intro u j p hd
  have hu:GKey (e u)=LKey u:=congrFun
    (congrArg DFunLike.coe (actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw)) u
  obtain ⟨l,hl,he⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (LKey u)).mp ⟨u,rfl⟩
  obtain ⟨i,hi⟩:=hRestrict l hl
  have hidx:i=e u:=GKey.injective ((congrArg Sigma.fst hi).trans (he.trans hu.symm))
  subst i
  have htarget:=hSend (e u) j p (by simpa [hi] using hl) hd
  obtain ⟨v,hv⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (GKey j)).mpr
    ⟨actualExplicitAbsoluteSlotLabelJan02 GKey OP CP d j,htarget,rfl⟩
  have hv':GKey (e v)=LKey v:=congrFun
    (congrArg DFunLike.coe (actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw)) v
  exact ⟨v,GKey.injective (hv'.trans hv)⟩

/-- Actual local dependent O/C assignment exists by original
physical target closure and uses exactly the same Path atoms.
Recast only along the exact equality of physical key embeddings. -/
def actualExplicitCanonicalLocalAssignmentJan02:
    ActualOldLaterInheritedWickAssignment432 W Al Cl:=
  (actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw) ▸
    actualSelectedFiberRestrictionJan02 GKey e OP CP d
      (actualExplicitCanonicalLocalFiberClosedJan02 W A C d labels hRestrict hRaw hSend)

/-- Exact original absolute label at the canonical local input.
The global physical target path stays unchanged. Proof casts
are along the same physical embedding equality, not a new
relabeling or numerical path correspondence. -/
theorem actualExplicitCanonicalLocalAbsoluteEqJan02(u):
    actualExplicitAbsoluteSlotLabelJan02 LKey OP CP
      (actualExplicitCanonicalLocalAssignmentJan02 W A C d labels hRestrict hRaw hSend) u=
      actualExplicitAbsoluteSlotLabelJan02 GKey OP CP d (e u):=by
  have hk:=actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw
  unfold actualExplicitCanonicalLocalAssignmentJan02
  -- Transport the dependent key once; after this equality both
  -- sides have the exact original key and physical Path type.
  cases hk
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (actualExplicitAbsoluteFiberRestrictionJan02 GKey OP CP d e
      (actualExplicitCanonicalLocalFiberClosedJan02 W A C d labels hRestrict hRaw hSend) u)


/- Insert in ActualExplicitCanonicalLocalFiberJan02 immediately
after actualExplicitCanonicalLocalAbsoluteEqJan02, before section
end. Exact original actual selected local dependent assignment. -/
theorem actualExplicitCanonicalLocalAbsoluteMemJan02(u):
    actualExplicitAbsoluteSlotLabelJan02 LKey OP CP
      (actualExplicitCanonicalLocalAssignmentJan02 W A C d labels hRestrict hRaw hSend) u∈labels:=by
  obtain ⟨l,hl,he⟩:=(actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (LKey u)).mp ⟨u,rfl⟩
  obtain ⟨i,hi⟩:=hRestrict l hl
  have hu:GKey (e u)=LKey u:=congrFun
    (congrArg DFunLike.coe (actualExplicitCanonicalLocalFiberKeyJan02 W A C d labels hRestrict hRaw)) u
  have hi':i=e u:=GKey.injective ((congrArg Sigma.fst hi).trans (he.trans hu.symm))
  subst i
  rw [actualExplicitCanonicalLocalAbsoluteEqJan02 W A C d labels hRestrict hRaw hSend u,hi]
  exact hl

end
end Step17Source.Occupied.Marked
