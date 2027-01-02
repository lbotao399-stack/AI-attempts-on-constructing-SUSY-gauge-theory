import ActualExplicitGlobalComponentSignatureJan02
import ActualExplicitAbsoluteAssignmentLabelsJan02

/-! Actual master class projection with complete ordered source
labels, not the signature read set as a numerical dedup key.
Raw/Z population of the global class equals its projected local
image population, with no outside completion multiplicity.
Native source candidate; actual per-key source provenance
construction is separate from this receiver. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{I RR E K Optional Seed Source Chart:Type}
  [Fintype I][DecidableEq I][Fintype RR][Fintype E][DecidableEq E]
  [Fintype Seed][DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
variable (D SLog:ActualHeldPathFamily Chart NS NS)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:NS,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:NS,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
variable (mult:ActualStageExponentKey DP SP E→ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
variable (Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)(keys:List Key)
local notation "Record"=>ActualExplicitGlobalBranchRecordJan02 (I:=I) D SLog mult sites r Kset O keys
local notation "Sig"=>ActualExplicitComponentSignatureJan02 D SLog mult sites r Kset O

/-- Exact local original key record, including complete ordered
reads and all true role identity/ordinal data. Source is the
actual original per-key data, not evaluated numerical values
or an arbitrary full outside branch index. -/
structure ActualExplicitLocalSourceKeyJan02 where
  key:Key
  source:Source
  read:List Read
  raw:Finset (Link N.val)
  coarse:Finset (Link M.val)
  z:Finset I
  decorated:ActualOrdinaryDecoratedRead N.val M.val
  selectedIncidence:List Read
  rawComparisonIncidence:List Read

local notation "LocalKey"=>ActualExplicitLocalSourceKeyJan02 (I:=I)(Source:=Source)
  D SLog mult sites r Kset O

def actualExplicitLocalSourceProjectionJan02(B:Record)(source:Key→Source)(σ:Sig):List LocalKey:=
  (keys.filter (fun k=>k∈σ.members)).map (fun k=>
    ⟨k,source k,B.keyRead k,B.keyRaw k,B.keyCoarse k,B.keyZ k,B.table.decorated k,
      B.selectedIncidence k,B.rawComparisonIncidence k⟩)

/-- Equal complete local image records identify EVERY original
per-key source/read record at a retained key. In particular
the richer numerical guard trace cannot be replaced by an
equality of support signatures. No equality of outside keys. -/
theorem actualExplicitLocalProjectionEntryEqJan02
    (B C:Record)(source source':Key→Source)(σ:Sig)
    (hAll:∀k:Key,k∈keys)
    (h:actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys B source σ=
      actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys C source' σ)
    (k:Key)(hk:k∈σ.members):
    (⟨k,source k,B.keyRead k,B.keyRaw k,B.keyCoarse k,B.keyZ k,B.table.decorated k,
      B.selectedIncidence k,B.rawComparisonIncidence k⟩:LocalKey)=
    (⟨k,source' k,C.keyRead k,C.keyRaw k,C.keyCoarse k,C.keyZ k,C.table.decorated k,
      C.selectedIncidence k,C.rawComparisonIncidence k⟩:LocalKey):=by
  classical
  let e:LocalKey:=⟨k,source k,B.keyRead k,B.keyRaw k,B.keyCoarse k,B.keyZ k,B.table.decorated k,
      B.selectedIncidence k,B.rawComparisonIncidence k⟩
  have he:e∈actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys B source σ:=by
    apply List.mem_map.mpr
    exact ⟨k,List.mem_filter.mpr ⟨hAll k,by simpa using hk⟩,rfl⟩
  rw [h] at he
  obtain ⟨j,hj,hje⟩:=List.mem_map.mp he
  have hjk:j=k:=congrArg (fun v:LocalKey=>v.key) hje
  subst j
  exact hje.symm

theorem actualExplicitLocalProjectionSourceEqJan02
    (B C:Record)(source source':Key→Source)(σ:Sig)
    (hAll:∀k:Key,k∈keys)
    (h:actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys B source σ=
      actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys C source' σ)
    (k:Key)(hk:k∈σ.members):source k=source' k:=
  congrArg (fun v:LocalKey=>v.source) (actualExplicitLocalProjectionEntryEqJan02
    D SLog mult sites r Kset O keys B C source source' σ hAll h k hk)

def actualExplicitLocalProjectionRawJan02(ls:List LocalKey):Finset (Link N.val):=
  ls.foldr (fun a acc=>a.raw∪acc) ∅
def actualExplicitLocalProjectionZJan02(ls:List LocalKey):Finset I:=
  ls.foldr (fun a acc=>a.z∪acc) ∅

theorem actualExplicitLocalProjectionRawMemJan02(B:Record)(source:Key→Source)(σ:Sig)
    (hAll:∀k:Key,k∈keys)(e:Link N.val):
    e∈actualExplicitLocalProjectionRawJan02 D SLog mult sites r Kset O
      (actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys B source σ)↔
      e∈σ.members.biUnion B.keyRaw:=by
  classical
  have hfold:∀ls:List LocalKey,e∈actualExplicitLocalProjectionRawJan02 D SLog mult sites r Kset O ls↔
      ∃a∈ls,e∈a.raw:=by
    intro ls
    induction ls with
    | nil=>simp [actualExplicitLocalProjectionRawJan02]
    | cons a ls ih=>simp [actualExplicitLocalProjectionRawJan02,ih]
  rw [hfold]
  simp [actualExplicitLocalSourceProjectionJan02,hAll]

theorem actualExplicitLocalProjectionZMemJan02(B:Record)(source:Key→Source)(σ:Sig)
    (hAll:∀k:Key,k∈keys)(e:I):
    e∈actualExplicitLocalProjectionZJan02 D SLog mult sites r Kset O
      (actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys B source σ)↔
      e∈σ.members.biUnion B.keyZ:=by
  classical
  have hfold:∀ls:List LocalKey,e∈actualExplicitLocalProjectionZJan02 D SLog mult sites r Kset O ls↔
      ∃a∈ls,e∈a.z:=by
    intro ls
    induction ls with
    | nil=>simp [actualExplicitLocalProjectionZJan02]
    | cons a ls ih=>simp [actualExplicitLocalProjectionZJan02,ih]
  rw [hfold]
  simp [actualExplicitLocalSourceProjectionJan02,hAll]

variable {Branch:Type}(allBranches:Finset Branch)(table:Branch→Record)
variable (source:Branch→Key→Source)
variable (w:Windows I (Link N.val×Fin 3))(baseExplicit:Sig→Finset I)
local notation "Group" anchor σ=>actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O
  L cutN keys allBranches table anchor σ

/-- Deduplicate ONLY literally identical complete local occurrence
records. Outside completions are absent; Source must carry every
true local original role/region/path/variant identity. -/
def actualExplicitDistinctLocalSourceRosterJan02(anchor:Key)(σ:Sig):Finset (List LocalKey):=by
  classical
  exact (Group anchor σ).image (fun b=>
    actualExplicitLocalSourceProjectionJan02 D SLog mult sites r Kset O keys
      (table b) (source b) σ)

local notation "Local" anchor σ=>actualExplicitDistinctLocalSourceRosterJan02 D SLog mult sites r
  Kset O L cutN keys allBranches table source anchor σ

theorem actualExplicitLocalRawPopulationEqJan02(anchor:Key)(σ:Sig)(hAll:∀k:Key,k∈keys):
    (Local anchor σ).biUnion (actualExplicitLocalProjectionRawJan02 D SLog mult sites r Kset O)=
      actualExplicitComponentRawUnionJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor σ:=by
  classical
  ext e
  simp only [actualExplicitComponentRawUnionJan02,actualExplicitDistinctLocalSourceRosterJan02,
    Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,he⟩
    exact ⟨b,hb,(actualExplicitLocalProjectionRawMemJan02 D SLog mult sites r Kset O keys
      (table b) (source b) σ hAll e).mp he⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨_,⟨b,hb,rfl⟩,(actualExplicitLocalProjectionRawMemJan02 D SLog mult sites r Kset O keys
      (table b) (source b) σ hAll e).mpr he⟩

theorem actualExplicitLocalZPopulationEqJan02(anchor:Key)(σ:Sig)(hAll:∀k:Key,k∈keys):
    baseExplicit σ∪(Local anchor σ).biUnion (actualExplicitLocalProjectionZJan02 D SLog mult sites r Kset O)=
      actualExplicitComponentZSparseJan02 D SLog mult sites r Kset O L cutN keys allBranches table baseExplicit anchor σ:=by
  classical
  congr 1
  ext e
  simp only [actualExplicitComponentZSparseJan02,actualExplicitDistinctLocalSourceRosterJan02,
    Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,he⟩
    exact ⟨b,hb,(actualExplicitLocalProjectionZMemJan02 D SLog mult sites r Kset O keys
      (table b) (source b) σ hAll e).mp he⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨_,⟨b,hb,rfl⟩,(actualExplicitLocalProjectionZMemJan02 D SLog mult sites r Kset O keys
      (table b) (source b) σ hAll e).mpr he⟩

end
end Step17Source.Occupied.Marked
