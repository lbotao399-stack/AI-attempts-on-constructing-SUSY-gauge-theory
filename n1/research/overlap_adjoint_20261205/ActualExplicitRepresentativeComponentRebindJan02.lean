import ActualExplicitLocalMasterProjectionJan02
import B7ActualOldGammaFullOwnerRoster432
import B7ActualOldGammaOptionalScalarPartition432

/-! Reenter the EXISTING actual local component consumer from
the complete representative graph, not the pre-role skeleton.
The old global owner wrapper adds its 500r hull, already
present on the completed actual table; exact idempotence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{I RR E K Optional Seed Chart:Type}
  [Fintype I][DecidableEq I][Fintype RR][Fintype E][DecidableEq E]
  [Fintype Seed][DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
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
variable (B:Record)(h:B.table.admissible)
local notation "ReboundRead"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN
  B.table.decorated

/-- The old local consumer's mandatory owner wrapper gives the
SAME complete raw/projected read record: it only unions the
already included actual original owner hull, not new vertices. -/
theorem actualExplicitReboundReadExactJan02:
    ReboundRead=fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (B.table.decorated k):=by
  funext k
  unfold actualOldGlobalOwnerDecoratedGraphRead432
  cases hk:k.val with
  | inl o=>
    have hh:=B.ownerHullRead h k o hk
    simp [hk,actualOldOrdinaryProjectedGraphAdapter432,Finset.union_eq_left.mpr hh]
  | inr a=>simp [hk]

/-- Exact old expected local consumer component, now with
true completed representative graph (never pre-role c). -/
def actualExplicitReboundComponentJan02(anchor:Key):
    ActualPhysicalComponent N M L cutN Bank ReboundRead:=by
  let c0:=actualOldLaterBranchComponent432 DP SP mult Bset Kset O L cutN anchor B.table
  refine ⟨c0.val,?_⟩
  rw [actualExplicitReboundReadExactJan02 D SLog mult sites r Kset O cutN keys B h]
  exact c0.property

theorem actualExplicitReboundComponentMembersJan02(anchor:Key):
    (actualExplicitReboundComponentJan02 D SLog mult sites r Kset O L cutN keys B h anchor).val=
      actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B anchor:=rfl

/-- Existing exact numerical owner/optional consumers can now use
this literal c with read0=B.table.decorated. The member set is
exactly the master true component. -/
def actualExplicitReboundOwnersJan02(anchor:Key):Finset Owner:=
  actualOldGammaFullOwners432 sites r mult Kset O L cutN B.table.decorated
    (actualExplicitReboundComponentJan02 D SLog mult sites r Kset O L cutN keys B h anchor)

def actualExplicitReboundOptionalJan02(anchor:Key):Finset Optional:=
  actualOldGammaCurrentOptional432 sites r mult Kset O L cutN B.table.decorated
    (actualExplicitReboundComponentJan02 D SLog mult sites r Kset O L cutN keys B h anchor)

theorem actualExplicitReboundOwnerMemberJan02(anchor:Key)(o:Bset):
    o.val∈actualExplicitReboundOwnersJan02 D SLog mult sites r Kset O L cutN keys B h anchor↔
      actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o∈
        actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B anchor:=
  actualOldGammaFullOwnerMem432 sites r mult Kset O L cutN B.table.decorated _ o

theorem actualExplicitReboundOptionalMemberJan02(anchor:Key)(q:O):
    q.val∈actualExplicitReboundOptionalJan02 D SLog mult sites r Kset O L cutN keys B h anchor↔
      actualOldCurrentOptionalGasKey432 sites r mult Kset O q∈
        actualExplicitGlobalComponentKeysJan02 D SLog mult sites r Kset O L cutN keys B anchor:=
  actualOldGammaCurrentOptionalMem432 sites r mult Kset O L cutN B.table.decorated _ q

end
end Step17Source.Occupied.Marked
