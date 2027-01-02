import ActualExplicitPriorGuardUsedRecipeJan02
import ActualOldProvenanceRegisteredBranchFromReads432
import ActualOriginalRHSBranchTableWithMarginJan02
import B7ActualOldComponentExplicitUsedMarginal432

/-! True selected branch occurrence population and physical Used union.
Branch tables must be formed from proof-free structural recipes BEFORE
the numerical Used-dependent records. No filtering by a numerical
coefficient and no arbitrary global full-lattice observer. The exact
actual selected branch/owner/optional packet source and covering
receipt are explicit; a separate locality bound is required.
Source-only native candidate pending strict replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualExteriorCoefficientRead851 XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators

section CompleteBranchKey
variable {N M : ℕ+}{Read : Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Bs" => Finset (SignedSlot (Slot N.val))
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
variable (W0 : ActualOldResolvedWick432 N M Read)
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
/-- Literal tracked finite assignment instance of
ActualOldProvenanceRegisteredBranchFromReads432, retained on
the exact original finite kept W0 bank. -/
local instance (A C:Bs):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

/-- Each actual occurrence remains distinct: selected Duhamel word
index j, literal two physical basis sets, one complete ordered
Wick assignment to the actual kept paths, and the actual basis
record at each numbered old role. Shape valid by construction;
true unaggregated tensor/leg admission remains a branch predicate. -/
abbrev ActualExplicitBranchKeyJan02 (wordCount rolesCount : ℕ) :=
  Σ j:Fin wordCount,Σ A:Bs,Σ C:Bs,
    ActualOldLaterInheritedWickAssignment432 W0 A C ×
      (Fin rolesCount→Bs×Bs)

def actualExplicitBranchFintypeJan02 (wordCount rolesCount : ℕ) :
    Fintype (ActualExplicitBranchKeyJan02 W0 wordCount rolesCount) := by
  classical infer_instance

/-- The exact length-indexing conversion neither changes order
nor deletes repetitions of the old basis record. -/
theorem actualBasisListRepresented (rolesCount:ℕ)(bs:List (Bs×Bs))
    (hlen:bs.length=rolesCount):
    ∃ b:Fin rolesCount→Bs×Bs,List.ofFn b=bs := by
  subst rolesCount
  exact ⟨bs.get,List.ofFn_get bs⟩

variable {Mark:Type}[Fintype Mark]
abbrev ActualExplicitSplitShapeJan02 (rolesCount:ℕ) :=
  Fin rolesCount→Finset Mark×Finset Mark

theorem actualSplitListRepresented (rolesCount:ℕ)
    (cs:List (Finset Mark×Finset Mark))(hlen:cs.length=rolesCount):
    ∃ b:ActualExplicitSplitShapeJan02 (Mark:=Mark) rolesCount,List.ofFn b=cs := by
  subst rolesCount
  exact ⟨cs.get,List.ofFn_get cs⟩
end CompleteBranchKey

section PhysicalUnion
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I : Type}[Fintype I][DecidableEq I]
variable {Branch Key Owner Optional : Type}
variable (accepted:Finset Branch)(keys:Finset Key)
variable (owners:Finset Owner)(optionals:Finset Optional)
local notation "Packet"=>ActualOldCurrentReadPacket432 n m I
variable (prior:Branch→Key→Packet)(mandatory:Owner→Packet)(optional:Optional→Packet)
variable (branchRaw:Branch→Finset (Link n))
variable (baseRaw:Finset (Link n))(explicitZ:Finset I)
variable (w:Windows I (Link n×Fin 3))

/-- The actual original branchRaw is the literal complete
BT.completeRead raw closure plus genuine global raw guard.
All potentially selected branch-dependent packets are included
before choosing the numerical Used law; no independent sample.
The source supplies precisely the actual structurally admitted
branch family, not nonzero numeric branches. -/
def actualCompleteSelectedRawRosterJan02 : Finset (Link n) :=
  baseRaw ∪
    (accepted.biUnion (fun b=>branchRaw b ∪ keys.biUnion (fun k=>(prior b k).raw))) ∪
    (owners.biUnion (fun o=>(mandatory o).raw)) ∪
    (optionals.biUnion (fun q=>(optional q).raw))

def actualCompleteSelectedZSparseJan02 : Finset I :=
  explicitZ ∪
    (accepted.biUnion (fun b=>keys.biUnion (fun k=>(prior b k).z))) ∪
    (owners.biUnion (fun o=>(mandatory o).z)) ∪
    (optionals.biUnion (fun q=>(optional q).z))

/-- Whole-color saturation of the actual Gaussian endpoints does
not add a new physical read link to Sraw; it only extends selected
Gaussian coordinates at that original endpoint. -/
def actualCompleteSelectedZRosterJan02 : Finset I :=
  actualOldUsedCoordinates432 w
    ((actualCompleteSelectedZSparseJan02 accepted keys owners optionals prior mandatory optional explicitZ)
      .image (fun i=>(w.loc i).1))

local notation "Sraw"=>actualCompleteSelectedRawRosterJan02 accepted keys owners optionals
  prior mandatory optional branchRaw baseRaw
local notation "Zreads"=>actualCompleteSelectedZRosterJan02 accepted keys owners optionals
  prior mandatory optional explicitZ w
local notation "Used"=>actualOldComponentCoordinates432 w Sraw Zreads

theorem actualBranchRaw_in (b:Branch)(hb:b∈accepted):branchRaw b⊆Sraw:=by
  intro e he
  unfold actualCompleteSelectedRawRosterJan02
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_union.mpr (Or.inl he)⟩))))))

theorem actualPriorRaw_in (b:Branch)(hb:b∈accepted)(k:Key)(hk:k∈keys):
    (prior b k).raw⊆Sraw:=by
  intro e he
  unfold actualCompleteSelectedRawRosterJan02
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_union.mpr
      (Or.inr (Finset.mem_biUnion.mpr ⟨k,hk,he⟩))⟩))))))

theorem actualOwnerRaw_in (o:Owner)(ho:o∈owners):(mandatory o).raw⊆Sraw:=by
  intro e he
  unfold actualCompleteSelectedRawRosterJan02
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨o,ho,he⟩))))

theorem actualOptionalRaw_in (o:Optional)(ho:o∈optionals):(optional o).raw⊆Sraw:=by
  intro e he
  unfold actualCompleteSelectedRawRosterJan02
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨o,ho,he⟩))

theorem actualZSeed_in (i:I)
    (hi:i∈actualCompleteSelectedZSparseJan02 accepted keys owners optionals prior mandatory optional explicitZ):
    i∈Zreads:=by
  unfold actualCompleteSelectedZRosterJan02
  exact (actualOldUsedCoordinates_mem432 w _ i).mpr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

theorem actualPriorZ_in (b:Branch)(hb:b∈accepted)(k:Key)(hk:k∈keys):
    (prior b k).z⊆Zreads:=by
  intro i hi
  apply actualZSeed_in
  unfold actualCompleteSelectedZSparseJan02
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_biUnion.mpr ⟨k,hk,hi⟩⟩))))))

theorem actualOwnerZ_in (o:Owner)(ho:o∈owners):(mandatory o).z⊆Zreads:=by
  intro i hi
  apply actualZSeed_in
  unfold actualCompleteSelectedZSparseJan02
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨o,ho,hi⟩))))

theorem actualOptionalZ_in (o:Optional)(ho:o∈optionals):(optional o).z⊆Zreads:=by
  intro i hi
  apply actualZSeed_in
  unfold actualCompleteSelectedZSparseJan02
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨o,ho,hi⟩))

/-- Raw link's complete active colors are in the same actual Used.
This is the exact post-Used proof field for each selected E/K,
provided its original guard links are in the actual raw roster,
or explicitly included among the original coordinate endpoints. -/
theorem actualRawLinkColorsUsed (e:Link n)(he:e∈Sraw)(i:I)
    (hloc:(w.loc i).1=e):i∈Used:=by
  apply Finset.mem_union.mpr
  left
  apply (actualOldUsedCoordinates_mem432 w Sraw i).mpr
  rw [hloc]
  exact he

theorem actualExplicitColorUsed (i:I)(hi:i∈Zreads):i∈Used:=
  Finset.mem_union.mpr (Or.inr hi)

/-- No factor from the number of accepted branches: if every
genuine complete branch and owner packet is contained in one fixed
physical component cover, their finite union is contained there.
The actual graph-mask locality must provide this cover, not global
full lattice. -/
theorem actualSelectedRawWithinCover (X:Finset (Link n))
    (hbase:baseRaw⊆X)
    (hbranch:∀b∈accepted,branchRaw b⊆X)
    (hprior:∀b∈accepted,∀k∈keys,(prior b k).raw⊆X)
    (howner:∀o∈owners,(mandatory o).raw⊆X)
    (hopt:∀o∈optionals,(optional o).raw⊆X):Sraw⊆X:=by
  intro e he
  unfold actualCompleteSelectedRawRosterJan02 at he
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · rcases Finset.mem_union.mp he with he|he
      · exact hbase he
      · obtain ⟨b,hb,he⟩:=Finset.mem_biUnion.mp he
        rcases Finset.mem_union.mp he with he|he
        · exact hbranch b hb he
        · obtain ⟨k,hk,he⟩:=Finset.mem_biUnion.mp he
          exact hprior b hb k hk he
    · obtain ⟨o,ho,he⟩:=Finset.mem_biUnion.mp he
      exact howner o ho he
  · obtain ⟨o,ho,he⟩:=Finset.mem_biUnion.mp he
    exact hopt o ho he

end PhysicalUnion
end Step17Source.Occupied.Marked
end
