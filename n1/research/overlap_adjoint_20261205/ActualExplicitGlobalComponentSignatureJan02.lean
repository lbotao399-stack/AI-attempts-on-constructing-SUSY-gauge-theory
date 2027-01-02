import ActualExplicitGlobalBranchRegistryJan02
import ActualExplicitBranchUsedPopulationJan02

/-! Complete original branch → exact actual projected component →
fixed target and exclusive structural branch class. All physical
key reads are already present in the global table. This does not
pretend the pre-role skeleton were the actual component, and never
uses numeric zeros. Same global branch occurrence id and original
ordered local component reads. Source-only native. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
variable {N M:ℕ+}{I RR E K Optional Seed Mark Region Chart:Type}
  [Fintype I][DecidableEq I][Fintype RR][Fintype E][DecidableEq E]
  [Fintype Seed][DecidableEq K][DecidableEq Optional]
  [Fintype Mark][LinearOrder Mark][DecidableEq Region]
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
local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) DP SP mult Bset Kset O
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (keys:List Key)
local notation "Record"=>ActualExplicitGlobalBranchRecordJan02 (I:=I) D SLog mult sites r Kset O keys

/-- Any actual complete physical fine-site token shared by
two original keys joins them in the REAL graph of the complete
branch. The actual decorated table remains unchanged. -/
theorem actualExplicitGlobalSharedFineSiteJan02(B:Record)(h:B.table.admissible)(a b:Key)(x:Site N.val)
    (ha:(.fineSite x:Read)∈B.keyRead a)(hb:(.fineSite x:Read)∈B.keyRead b):
    (actualProjectedDecoratedComponents N M L cutN
      (fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k))).Reachable a b:=by
  have hD:B.table.decorated=fun k=>actualOldOrdinaryDecorateOwnerRead432
      (B.keyBase k) (B.keyRead k) (B.keyRaw k) (B.keyCoarse k):=
    funext (B.decoratedExact h)
  rw [hD,actualOldOrdinaryProjectedGraphAdapter_graph432]
  exact actualOldOrdinaryOwnerSharedFineSiteJoin432 B.keyBase B.keyRead B.keyRaw B.keyCoarse L a b x ha hb

theorem actualExplicitGlobalSharedCoarseSiteJan02(B:Record)(h:B.table.admissible)(a b:Key)(x:Site M.val)
    (ha:(.coarseSite x:Read)∈B.keyRead a)(hb:(.coarseSite x:Read)∈B.keyRead b):
    (actualProjectedDecoratedComponents N M L cutN
      (fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k))).Reachable a b:=by
  apply actualProjectedSharedRead_join N M L cutN _ a b (toNativeSite x)
  · rw [actualOldOrdinaryProjectedGraphAdapter_support432,B.decoratedExact h a]
    exact actualOldOrdinaryDecorateOwnerCoarseSite432 (B.keyBase a) (B.keyRead a) (B.keyRaw a) (B.keyCoarse a) L x ha
  · rw [actualOldOrdinaryProjectedGraphAdapter_support432,B.decoratedExact h b]
    exact actualOldOrdinaryDecorateOwnerCoarseSite432 (B.keyBase b) (B.keyRead b) (B.keyRaw b) (B.keyCoarse b) L x hb

/-- Literal input/send/accept incidence on the true global
branch. Every pair sharing its target read is necessarily
inside one actual component, even if its numerical kernel
coefficient is zero. -/
theorem actualExplicitGlobalSelectedSendJoinJan02(B:Record)(h:B.table.admissible)(a b:Key)(x:Site N.val)
    (ha:(.fineSite x:Read)∈B.selectedIncidence a)(hb:(.fineSite x:Read)∈B.selectedIncidence b):
    (actualProjectedDecoratedComponents N M L cutN
      (fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k))).Reachable a b:=
  actualExplicitGlobalSharedFineSiteJan02 D SLog mult sites r Kset O L cutN keys B h a b x
    (B.selectedIncidenceRead h a _ ha) (B.selectedIncidenceRead h b _ hb)

/-- Even deleted raw comparison letters force the actual
region join at coincident physical sites. -/
theorem actualExplicitGlobalRawComparisonJoinJan02(B:Record)(h:B.table.admissible)(a b:Key)(x:Site N.val)
    (ha:(.fineSite x:Read)∈B.rawComparisonIncidence a)(hb:(.fineSite x:Read)∈B.rawComparisonIncidence b):
    (actualProjectedDecoratedComponents N M L cutN
      (fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k))).Reachable a b:=
  actualExplicitGlobalSharedFineSiteJan02 D SLog mult sites r Kset O L cutN keys B h a b x
    (B.rawComparisonIncidenceRead h a _ ha) (B.rawComparisonIncidenceRead h b _ hb)

theorem actualExplicitGlobalOpenTargetJoinJan02(B:Record)(h:B.table.admissible)(a b:Key)(x:Site M.val)
    (ha:(.coarseSite x:Read)∈B.selectedIncidence a)(hb:(.coarseSite x:Read)∈B.selectedIncidence b):
    (actualProjectedDecoratedComponents N M L cutN
      (fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k))).Reachable a b:=
  actualExplicitGlobalSharedCoarseSiteJan02 D SLog mult sites r Kset O L cutN keys B h a b x
    (B.selectedIncidenceRead h a _ ha) (B.selectedIncidenceRead h b _ hb)

/-- Recompute the actual original component from the full global
branch table, not from the pre-role skeleton. -/
def actualExplicitGlobalComponentKeysJan02 (B:Record)(anchor:Key):Finset Key:=
  (actualOldLaterBranchComponent432 DP SP mult Bset Kset O L cutN anchor B.table).1

def actualExplicitGlobalComponentReadListJan02 (B:Record)(anchor:Key):List Read:=
  (keys.filter (fun k=>decide (k∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r
    Kset O L cutN keys B anchor))).flatMap B.keyRead

/-- Literal reachable-component equivalence, for the actual
projected graph of the fully decorated global table. -/
theorem actualExplicitGlobalComponentAnchorMemJan02(B:Record)(a:Key):
    a∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B a:=by
  unfold actualExplicitGlobalComponentKeysJan02 actualOldLaterBranchComponent432 actualPhysicalComponentOf
  rw [actualSelectedGasComponent_mem]
  exact SimpleGraph.Reachable.refl _

theorem actualExplicitGlobalComponentEqOfMemJan02(B:Record)(a b:Key)
    (hb:b∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B a):
    actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B a=
      actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B b:=by
  unfold actualExplicitGlobalComponentKeysJan02 actualOldLaterBranchComponent432 actualPhysicalComponentOf at hb ⊢
  rw [actualSelectedGasComponent_mem] at hb
  ext k
  rw [actualSelectedGasComponent_mem,actualSelectedGasComponent_mem]
  constructor
  · intro h; exact hb.symm.trans h
  · intro h; exact hb.trans h

/-- Choose the first original globally ordered key of the
recomputed component, NOT the first numerical nonzero. This
removes duplicate anchor enumeration of the same component. -/
def actualExplicitGlobalComponentAnchorJan02(B:Record)(a:Key):Option Key:=
  (keys.filter (fun k=>decide (k∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r
    Kset O L cutN keys B a))).head?

theorem actualExplicitGlobalComponentAnchorEqOfMemJan02(B:Record)(a b:Key)
    (hb:b∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B a):
    actualExplicitGlobalComponentAnchorJan02 D SLog mult sites r Kset O L cutN keys B a=
      actualExplicitGlobalComponentAnchorJan02 D SLog mult sites r Kset O L cutN keys B b:=by
  unfold actualExplicitGlobalComponentAnchorJan02
  rw [actualExplicitGlobalComponentEqOfMemJan02 D SLog mult sites r Kset O L cutN keys B a b hb]

theorem actualExplicitGlobalComponentAnchorExistsJan02(B:Record)(a:Key)(hAll:∀k:Key,k∈keys):
    ∃b:Key,actualExplicitGlobalComponentAnchorJan02 D SLog mult sites r Kset O L cutN keys B a=some b ∧
    b∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B a:=by
  classical
  let ls:=keys.filter (fun k=>decide (k∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r
    Kset O L cutN keys B a))
  have ha:a∈ls:=List.mem_filter.mpr ⟨hAll a,by
    simpa using actualExplicitGlobalComponentAnchorMemJan02 D SLog mult sites r Kset O L cutN keys B a⟩
  cases he:ls with
  | nil=>simp [he] at ha
  | cons b bs=>
    refine ⟨b,?_ ,?_⟩
    · change ls.head?=some b
      rw [he]
      rfl
    have hb:b∈ls:=by simp [he]
    simpa using (List.mem_filter.mp hb).2

/-- Distinct raw list occurrences remain inside each B. The
signature read set is only the fixed structural target of the
original mask. It must not be used as a coefficient dedup key. -/
structure ActualExplicitComponentSignatureJan02 where
  members:Finset Key
  support:Finset (NativeSite M.val)
  reads:Finset Read

local notation "Sig"=>ActualExplicitComponentSignatureJan02 D SLog mult sites r Kset O
def actualExplicitGlobalComponentSignatureJan02 (B:Record)(anchor:Key):Sig:=
  let ks:=actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B anchor
  ⟨ks,actualSelectedGasComponentSupport N M L cutN Bank
    (fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k)) ks,
    (actualExplicitGlobalComponentReadListJan02 D SLog mult sites r Kset O L cutN keys B anchor).toFinset⟩

/-- The physical decorated table remains globally complete when
reading a single component. Only the original target's complete
read word is restricted to its own ordered keys. -/
def actualExplicitGlobalComponentTableJan02 (B:Record)(anchor:Key):Table:=
  {B.table with completeRead:=actualExplicitGlobalComponentReadListJan02 D SLog mult sites r
    Kset O L cutN keys B anchor}

theorem actualExplicitGlobalComponentAdmittedJan02(B:Record)(anchor:Key)(h:B.table.admissible):
    let σ:=actualExplicitGlobalComponentSignatureJan02 D SLog mult sites r Kset O L cutN keys B anchor
    actualOldLaterBranchAdmissible432 DP SP mult Bset Kset O L cutN anchor σ.members σ.support σ.reads
      (actualExplicitGlobalComponentTableJan02 D SLog mult sites r Kset O L cutN keys B anchor):=by
  classical
  dsimp [actualExplicitGlobalComponentSignatureJan02,actualExplicitGlobalComponentTableJan02]
  unfold actualOldLaterBranchAdmissible432
  exact ⟨h,rfl,rfl,fun v hv=>List.mem_toFinset.mpr hv⟩

/-- The old admissibility only requests completeRead⊆targetReads.
To form a DISJOINT structural refinement, require the same exact
signature as a separate group ticket. This does not weaken or
change the old mask, and avoids counting a strict read subset
again in a larger target class. -/
variable {Branch:Type}(allBranches:Finset Branch)(table:Branch→Record)
def actualExplicitComponentBranchClassJan02(anchor:Key)(σ:Sig):Finset Branch:=by
  classical
  exact allBranches.filter (fun b=>
    (table b).table.admissible ∧
    actualExplicitGlobalComponentAnchorJan02 D SLog mult sites r Kset O L cutN keys (table b) anchor=some anchor ∧
    actualExplicitGlobalComponentSignatureJan02 D SLog mult sites r Kset O L cutN keys (table b) anchor=σ)

theorem actualExplicitComponentClassUniqueJan02(anchor:Key)(σ τ:Sig)(b:Branch)
    (hσ:b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor σ)
    (hτ:b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor τ):
    σ=τ:=by
  classical
  have hs:=(Finset.mem_filter.mp hσ).2.2.2
  have ht:=(Finset.mem_filter.mp hτ).2.2.2
  exact hs.symm.trans ht

theorem actualExplicitComponentClassCoversJan02(anchor:Key)(b:Branch)(hb:b∈allBranches)
    (ha:(table b).table.admissible)
    (hanchor:actualExplicitGlobalComponentAnchorJan02 D SLog mult sites r Kset O L cutN keys
      (table b) anchor=some anchor):
    b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor
      (actualExplicitGlobalComponentSignatureJan02 D SLog mult sites r Kset O L cutN keys (table b) anchor):=by
  classical
  exact Finset.mem_filter.mpr ⟨hb,ha,hanchor,rfl⟩

/-- Every valid branch component has a class at its actual
first original anchor, even when a pre-role component has been
strictly enlarged by the complete native owner/path reads. -/
theorem actualExplicitEveryGlobalComponentClassJan02(a:Key)(b:Branch)
    (hAll:∀k:Key,k∈keys)(hb:b∈allBranches)(ha:(table b).table.admissible):
    ∃ anchor:Key,anchor∈actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys (table b) a ∧
      b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table
        anchor (actualExplicitGlobalComponentSignatureJan02 D SLog mult sites r Kset O L cutN keys (table b) anchor):=by
  obtain ⟨anchor,he,hm⟩:=actualExplicitGlobalComponentAnchorExistsJan02 D SLog mult sites r Kset O L cutN keys
    (table b) a hAll
  have hc:=actualExplicitGlobalComponentAnchorEqOfMemJan02 D SLog mult sites r Kset O L cutN keys
    (table b) a anchor hm
  exact ⟨anchor,hm,actualExplicitComponentClassCoversJan02 D SLog mult sites r Kset O L cutN keys
    allBranches table anchor b hb ha (hc.symm.trans he)⟩

/-- Exact old mask is valid inside the disjoint group ticket.
All original graph keys, support, and target read inclusion
are recomputed by its own original actual table. -/
theorem actualExplicitComponentClassOldMaskJan02(anchor:Key)(σ:Sig)(b:Branch)
    (hb:b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor σ):
    actualOldLaterBranchAdmissible432 DP SP mult Bset Kset O L cutN anchor σ.members σ.support σ.reads
      (actualExplicitGlobalComponentTableJan02 D SLog mult sites r Kset O L cutN keys (table b) anchor):=by
  classical
  have h:=(Finset.mem_filter.mp hb).2
  rw [←h.2.2]
  exact actualExplicitGlobalComponentAdmittedJan02 D SLog mult sites r Kset O L cutN keys (table b) anchor h.1

/-- Genuine per-component fixed Used population. Every accepted
global branch occurrence has its actual per-key raw closure and
explicit coordinates already registered in the decorated table;
do not re-evaluate the numerical fields to select them. This
union is structural only: it does not sum duplicate global
completions as local coefficients. -/
variable (w:Windows I (Link N.val×Fin 3))
variable (baseExplicit:Sig→Finset I)
def actualExplicitComponentRawUnionJan02(anchor:Key)(σ:Sig):Finset (Link N.val):=
  (actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table
    anchor σ).biUnion (fun b=>σ.members.biUnion (table b).keyRaw)

def actualExplicitComponentZSparseJan02(anchor:Key)(σ:Sig):Finset I:=
  baseExplicit σ ∪
    (actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table
      anchor σ).biUnion (fun b=>σ.members.biUnion (table b).keyZ)

def actualExplicitComponentZUnionJan02(anchor:Key)(σ:Sig):Finset I:=
  actualOldUsedCoordinates432 w
    ((actualExplicitComponentZSparseJan02 D SLog mult sites r Kset O L cutN keys allBranches table
      baseExplicit anchor σ).image (fun i=>(w.loc i).1))

theorem actualExplicitComponentRawIncludedJan02(anchor:Key)(σ:Sig)(b:Branch)(k:Key)
    (hb:b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor σ)
    (hk:k∈σ.members):(table b).keyRaw k⊆
      actualExplicitComponentRawUnionJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor σ:=by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_biUnion.mpr ⟨k,hk,he⟩⟩

theorem actualExplicitComponentZIncludedJan02(anchor:Key)(σ:Sig)(b:Branch)(k:Key)
    (hb:b∈actualExplicitComponentBranchClassJan02 D SLog mult sites r Kset O L cutN keys allBranches table anchor σ)
    (hk:k∈σ.members):(table b).keyZ k⊆
      actualExplicitComponentZUnionJan02 D SLog mult sites r Kset O L cutN keys allBranches table
        w baseExplicit anchor σ:=by
  intro i hi
  apply (actualOldUsedCoordinates_mem432 w _ i).mpr
  apply Finset.mem_image.mpr
  refine ⟨i,?_,rfl⟩
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,
    Finset.mem_biUnion.mpr ⟨k,hk,hi⟩⟩))

end Step17Source.Occupied.Marked
