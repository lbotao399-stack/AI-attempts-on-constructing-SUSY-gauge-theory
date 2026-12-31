import B7ActualOldOrdinaryNativeWindows432
import B7ActualOldPhysicalUsedWindowReindexRead432
import B7ActualOldComponentExplicitUsedMarginal432

/-! Actual old ordinary active/frozen and selected-window geometry
across full completions. A local physical link reads its tree bit and
actual seed-presence predicate in the true 10r neighborhoods of BOTH
parent endpoints. No global equality of seed lists. The shared
physical Used index is built from queried raw link color blocks
and explicit standardized Z columns, not matrix-only dependencies.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable (N M:ℕ+)(L:ℕ)(r:ℝ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {S1 S2:Type}[Fintype S1][Fintype S2]
variable (sites1:S1→Finset (NativeSite M.val))(sites2:S2→Finset (NativeSite M.val))
variable (tree1 tree2:Link N.val→Bool)
local notation "Y"=>NativeSite M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Act1"=>ActualOldOrdinaryActiveCol432 N M L sites1 r tree1
local notation "Act2"=>ActualOldOrdinaryActiveCol432 N M L sites2 r tree2
local notation "w1"=>actualOldOrdinaryNativeWindows432 N M L sites1 r tree1
local notation "w2"=>actualOldOrdinaryNativeWindows432 N M L sites2 r tree2

def actualOldOrdinaryLinkMaskQuery432(e:Link N.val):Finset Y:=by
  classical
  exact Finset.univ.filter fun y=>
    dist (nativeCenteredParent (m:=M.val) L e.1) y≤10*r∨
      dist (nativeCenteredParent (m:=M.val) L (advance e.1 e.2)) y≤10*r

def actualOldSeedPresence432{S:Type}(sites:S→Finset Y)(y:Y):Prop:=∃s:S,y∈sites s

theorem actualOldOrdinaryFrozenMaskReadEq432(e:Link N.val)(ht:tree1 e=tree2 e)
    (hs:∀y∈actualOldOrdinaryLinkMaskQuery432 N M L r e,
      actualOldSeedPresence432 M sites1 y↔actualOldSeedPresence432 M sites2 y):
    actualFrozenLink sites1 L r tree1 e=actualFrozenLink sites2 L r tree2 e:=by
  classical
  unfold actualFrozenLink
  rw [ht]
  congr 1
  apply propext
  constructor
  · rintro ⟨ht,s,y,hy,hd⟩
    obtain ⟨t,ht'⟩:=(hs y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩)).mp ⟨s,hy⟩
    exact ⟨ht,t,y,ht',hd⟩
  · rintro ⟨ht,s,y,hy,hd⟩
    obtain ⟨t,ht'⟩:=(hs y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩)).mpr ⟨s,hy⟩
    exact ⟨ht,t,y,ht',hd⟩

theorem actualOldOrdinaryActiveMaskReadEq432(e:Link N.val)(ht:tree1 e=tree2 e)
    (hs:∀y∈actualOldOrdinaryLinkMaskQuery432 N M L r e,
      actualOldSeedPresence432 M sites1 y↔actualOldSeedPresence432 M sites2 y):
    actualActiveLink sites1 L r tree1 e=actualActiveLink sites2 L r tree2 e:=by
  simp [actualActiveLink,ht,actualOldOrdinaryFrozenMaskReadEq432 N M L r sites1 sites2 tree1 tree2 e ht hs]

variable (Sraw:Finset (Link N.val))(Zphysical:Finset Col)

/-- Structural physical operand union; full Gauss color block
for raw physical link and exact explicit Z columns separately.
Pure matrix columns are never inserted by this definition. -/
def actualOldPhysicalUsedOperand432:Finset Col:=
  Sraw.product Finset.univ ∪ Zphysical

def actualOldPhysicalUsedCommon432:Finset Col:=
  (actualOldPhysicalUsedOperand432 N Sraw Zphysical).filter
    (fun q=>actualActiveLink sites1 L r tree1 q.1=true)

variable (hActive:∀q∈actualOldPhysicalUsedOperand432 N Sraw Zphysical,
  actualActiveLink sites1 L r tree1 q.1=actualActiveLink sites2 L r tree2 q.1)
local notation "J"=> ↥(actualOldPhysicalUsedCommon432 N M L r sites1 tree1 Sraw Zphysical)

def actualOldPhysicalUsedEmbedLeft432:J↪Act1:=
  ⟨fun q=>⟨q.val,by
    simp [actualOldOrdinaryActiveCols432,(Finset.mem_filter.mp q.property).2]⟩,
    fun _ _ h=>Subtype.ext (congrArg Subtype.val h)⟩

def actualOldPhysicalUsedEmbedRight432:J↪Act2:=
  ⟨fun q=>⟨q.val,by
    have h1:actualActiveLink sites1 L r tree1 q.val.1=true:=(Finset.mem_filter.mp q.property).2
    rw [hActive q.val (Finset.mem_filter.mp q.property).1] at h1
    simp [actualOldOrdinaryActiveCols432,h1]⟩,
    fun _ _ h=>Subtype.ext (congrArg Subtype.val h)⟩

local notation "e1"=>actualOldPhysicalUsedEmbedLeft432 N M L r sites1 tree1 Sraw Zphysical
local notation "e2"=>actualOldPhysicalUsedEmbedRight432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive

/-- Same physical location fixes exact actual doubled-midpoint
own window independent of far seeds and outer forest. Only
its active-membership tests must agree, supplied by the same
actual complete local 10r/trees read support. -/
def actualOldPhysicalUsedWindowGeometry432
    (hPatchActive:∀i:J,∀q∈w1.patch (e1 i),
      actualActiveLink sites1 L r tree1 q.1=actualActiveLink sites2 L r tree2 q.1):
    ActualOldLocalWindowGeometry432 w1 w2 e1 e2 where
  loc i:=rfl
  patch i:=rfl
  active i q hq:=by simp [actualOldOrdinaryNativeWindows432,
    actualOldOrdinaryActiveCols432,hPatchActive i q hq]

/-- Exact literal Used roster equivalence across the two
complete active-index sets. Physical explicit operands and
raw-link block remain the original same query union. -/
theorem actualOldPhysicalUsedLeftRange432(i:Act1):
    (∃j:J,e1 j=i)↔i∈actualOldComponentCoordinates432 w1 Sraw
      (Finset.univ.filter fun k:Act1=>k.val∈Zphysical):=by
  constructor
  · rintro ⟨j,rfl⟩
    have h: j.val∈actualOldPhysicalUsedOperand432 N Sraw Zphysical:=
      (Finset.mem_filter.mp j.property).1
    rcases Finset.mem_union.mp h with h|h
    · exact actualOldComponent_raw_mem432 w1 Sraw _ _ (Finset.mem_product.mp h).1
    · exact actualOldComponent_Z_mem432 w1 Sraw _ _ (by simp [h])
  · intro hi
    have h:i.val∈actualOldPhysicalUsedCommon432 N M L r sites1 tree1 Sraw Zphysical:=by
      apply Finset.mem_filter.mpr
      refine ⟨?_,by simpa [actualOldOrdinaryActiveCols432] using i.property⟩
      rcases Finset.mem_union.mp hi with hr|hz
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨(actualOldUsedCoordinates_mem432 w1 Sraw i).mp hr,Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hz).2
    exact ⟨⟨i.val,h⟩,Subtype.ext rfl⟩

theorem actualOldPhysicalUsedRightRange432(i:Act2):
    (∃j:J,e2 j=i)↔i∈actualOldComponentCoordinates432 w2 Sraw
      (Finset.univ.filter fun k:Act2=>k.val∈Zphysical):=by
  constructor
  · rintro ⟨j,rfl⟩
    have h: j.val∈actualOldPhysicalUsedOperand432 N Sraw Zphysical:=
      (Finset.mem_filter.mp j.property).1
    rcases Finset.mem_union.mp h with h|h
    · exact actualOldComponent_raw_mem432 w2 Sraw _ _ (Finset.mem_product.mp h).1
    · exact actualOldComponent_Z_mem432 w2 Sraw _ _ (by simp [h])
  · intro hi
    have ho:i.val∈actualOldPhysicalUsedOperand432 N Sraw Zphysical:=by
      rcases Finset.mem_union.mp hi with hr|hz
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨(actualOldUsedCoordinates_mem432 w2 Sraw i).mp hr,Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hz).2
    have ha:actualActiveLink sites2 L r tree2 i.val.1=true:=by
      simpa [actualOldOrdinaryActiveCols432] using i.property
    have h:i.val∈actualOldPhysicalUsedCommon432 N M L r sites1 tree1 Sraw Zphysical:=
      Finset.mem_filter.mpr ⟨ho,(hActive i.val ho).trans ha⟩
    exact ⟨⟨i.val,h⟩,Subtype.ext rfl⟩

/-- Selection of each actual row depends on all true possible
active columns. Equality of local mask predicates on those links
suffices even when far seed populations differ. -/
theorem actualOldCrossCompletionSelectedRowEq432{Row:Type}
    (potential1 potential2:Row→Finset (Link N.val))(a:Row)
    (hpot:potential1 a=potential2 a)
    (hA:∀e∈potential1 a,actualActiveLink sites1 L r tree1 e=
      actualActiveLink sites2 L r tree2 e):
    actualGeneratedSelectedRow sites1 L r tree1 potential1 a=
      actualGeneratedSelectedRow sites2 L r tree2 potential2 a:=by
  classical
  unfold actualGeneratedSelectedRow
  rw [←hpot]
  congr 1
  apply propext
  constructor
  · rintro ⟨q,hq,ha⟩
    exact ⟨q,hq,(hA q hq).symm.trans ha⟩
  · rintro ⟨q,hq,ha⟩
    exact ⟨q,hq,(hA q hq).trans ha⟩

end
end Step17Source.Occupied.Marked
