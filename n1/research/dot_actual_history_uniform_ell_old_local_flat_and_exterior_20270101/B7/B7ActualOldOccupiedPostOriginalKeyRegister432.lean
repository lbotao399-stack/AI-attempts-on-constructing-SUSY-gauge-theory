import B7ActualOldOccupiedPostCompleteWindowPacket432
import ActualOldSelectedComponentPostReadRegistry432

/-! Rebind actual selected native numbered post-role keys
to the original geometric protected graph/scalar registers.
Keep literal old path reads and explicit raw held Scl in
the actual register, no old incomplete graph equality and
no arbitrary re-selection from a numeric profile.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualGeneratedSeedGeometry851 ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {N M:ℕ+}{Chart E Seed K O:Type}[Fintype E][DecidableEq E][DecidableEq Seed]
  [DecidableEq K][DecidableEq O]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable [LinearOrder NS][DecidableEq NS][LinearOrder (EndLabel NS)]
variable (D SL:ActualHeldPathFamily Chart NS NS)
local instance : Fintype (ActualPostGraphKey D.shape):=by
  letI:∀i j:NS,Fintype (D.shape.Path i j):=D.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SL.shape):=by
  letI:∀i:NS,Fintype (SL.shape.Path i i):=fun i=>SL.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SL.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey D.shape SL.shape E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(Opt:Finset O)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset Opt
local notation "Key"=>ActualSelectedGasKey Bank
local notation "Post"=>ActualPostGraphKey D.shape⊕ActualClosedScalarKey SL.shape
variable (rD:ActualPathReadRegistry432 D.shape Read)(rS:ActualPathReadRegistry432 SL.shape Read)
variable (regG:ActualPostGraphKey D.shape→ActualOldOccupiedPostPathRegister432 N M)
variable (regS:ActualClosedScalarKey SL.shape→ActualOldOccupiedPostPathRegister432 N M)
variable (sclHeld:ActualClosedScalarKey SL.shape→Finset (Link M.val))

/-- Exact post-role geometric register retains old complete
path tokens, new original protected own tests and actual raw
Scl held links. This is an actual source attachment, not a new
numeric post vertex. Typed geometric source of regG/regS
must be shared across full whole-site/color resolutions. -/
def actualOldOccupiedPostRoleRegister432:Post→ActualOldOccupiedPostPathRegister432 N M
  | .inl p=>{regG p with tokens:=(regG p).tokens++rD p.1 p.2.1 p.2.2}
  | .inr p=>{regS p with tokens:=(regS p).tokens++rS p.1 p.1 p.2,
      baseHeld:=(regS p).baseHeld∪sclHeld p}

/-- Only the exact inherited stage exponent role is decoded.
B,K,O and comparison roles are not given a post profile. -/
def actualOldOccupiedPostRoleOfKeyRegister432(k:Key):Option (ActualOldOccupiedPostPathRegister432 N M):=
  (actualOldSelectedPostRoleOfKey432 D SL mult Bset Kset Opt k).map
    (actualOldOccupiedPostRoleRegister432 D SL rD rS regG regS sclHeld)

variable (postRead:Post→ActualOrdinaryDecoratedRead N.val M.val)
variable (base:Key→ActualOrdinaryDecoratedRead N.val M.val)

/-- Union complete actual post dependency into its CURRENT
numbered original vertex before graph; no redundant new gas
factor. Actual paths retain ordered concatenation, other
finite support fields use set union. -/
def actualOldOccupiedPostDecoratedUnion432
    (a b:ActualOrdinaryDecoratedRead N.val M.val):ActualOrdinaryDecoratedRead N.val M.val:=
  ⟨a.base∪b.base,a.paths++b.paths,a.slots∪b.slots,
    a.comparisonDeletedSlots∪b.comparisonDeletedSlots,
    a.positiveTests∪b.positiveTests,a.negativeTests∪b.negativeTests,
    a.priorityReads∪b.priorityReads,a.repairReads∪b.repairReads,
    a.tagLawReads∪b.tagLawReads,a.windowReads∪b.windowReads,
    a.frozenReads∪b.frozenReads,a.outputSupport∪b.outputSupport⟩

def actualOldOccupiedPostAttachOriginalKey432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  match actualOldSelectedPostRoleOfKey432 D SL mult Bset Kset Opt k with
  | some p=>actualOldOccupiedPostDecoratedUnion432 (base k) (postRead p)
  | none=>base k

theorem actualOldOccupiedPostAttachSupport432(L:ℕ)(k:Key)(p:Post)
    (hp:actualOldSelectedPostRoleOfKey432 D SL mult Bset Kset Opt k=some p):
    ordinaryOutputCompleteSupport L
      (actualOldOccupiedPostAttachOriginalKey432 D SL mult Bset Kset Opt postRead base k)=
    ordinaryOutputCompleteSupport L (base k)∪ordinaryOutputCompleteSupport L (postRead p):=by
  simp only [actualOldOccupiedPostAttachOriginalKey432,hp]
  -- exact support union distributes over every source field,
  -- projected fine image and ordered concatenated paths.
  simp [actualOldOccupiedPostDecoratedUnion432,ordinaryOutputCompleteSupport,
    ordinaryFineCompleteSupport,List.map_append,List.foldr_append,
    Finset.image_union,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]

end
end Step17Source.Occupied.Marked
