import ActualOldProvenanceRegisteredBranchFromReads432
import B7ActualOldWholeSiteActualBranchAdmission432

/-! Original Components §3 explicitly fixes eligibility on
whole site tensors BEFORE individual spin/color coordinates.
Build the actual prior-provenance graph branch's admission
from that fixed geometric record, including all zero-leg prior
owners. Its actual physical source 'other' is a fixed whole-site
record (current scalar/repair/chart/region legality), not a
color-indexed callback. The genuine numerical matching receipt
is still the actual generated record; no new mask or graph. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))


open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
variable {Seed:Type}[DecidableEq Seed]
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)


local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O

variable (keys:List Key)
local notation "Roles0"=>keys.filterMap (actualOldComponentInheritedRole432 D SLog mult Bset Kset O)
variable {Region:Type}[DecidableEq Region]
variable (regionKey:Region→Key)


variable (A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
variable (base:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (baseReads:Key→List Read)
variable (rawClosure:Key→List Read→Finset (Link N.val))
variable (coarseClosure:Key→List Read→Finset (Link M.val))
variable (targetKeys:List Key)
variable {Leg OPath PPath:Type}[Fintype Leg][DecidableEq Leg]
variable (R:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Key OPath PPath Read)

/-- A single fixed geometric record and the literal selected
prior guard owner roster determine this admission. The other
whole-site original constraints are attached to this record
once, independently of any spin/color assignment coordinates. -/
def actualOldFixedWholeSiteBranchAdmitted432(other:Prop):Prop:=
  (actualOldPregraphWholeSiteAllPriorOwners432 D SLog mult Bset Kset O R keys).admitted∧other

def actualOldRegisteredPhysicalBranchFromWholeSite432
    (other:Prop)(bs:List(Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=Roles0.length)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset):Table:=
  actualOldProvenanceRegisteredBranchPhysicalOwner432 D SLog mult W0 Bset Kset O keys regionKey
    A C d base baseReads rawClosure coarseClosure targetKeys
    (actualOldFixedWholeSiteBranchAdmitted432 D SLog mult Bset Kset O keys R other)
    bs hv hlen word hC

theorem actualOldRegisteredPhysicalBranchFromWholeSite_admissible432
    (other:Prop)(bs:List(Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=Roles0.length)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset):
    (actualOldRegisteredPhysicalBranchFromWholeSite432 D SLog mult W0
      Bset Kset O keys regionKey A C d base baseReads rawClosure coarseClosure targetKeys R
      other bs hv hlen word hC).admissible↔
      actualOldFixedWholeSiteBranchAdmitted432 D SLog mult Bset Kset O keys R other∧
        actualOldProvenancePhysicalMatch432 W0 A C d:=by
  rfl

/-- Every genuinely resolved numbered lift of THIS whole-site
geometric matching has exactly the fixed admission, independent
of its color coordinates. Invalid canonical/record choices are
zero by the original Wick source, not an extra color predicate. -/
theorem actualOldRegisteredPhysicalBranchFromWholeSite_matched432
    (other:Prop)(bs:List(Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
    (hlen:bs.length=Roles0.length)
    (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
    (hC:C⊆word.value.raw.toFinset)(hMatch:actualOldProvenancePhysicalMatch432 W0 A C d):
    (actualOldRegisteredPhysicalBranchFromWholeSite432 D SLog mult W0
      Bset Kset O keys regionKey A C d base baseReads rawClosure coarseClosure targetKeys R
      other bs hv hlen word hC).admissible↔
      actualOldFixedWholeSiteBranchAdmitted432 D SLog mult Bset Kset O keys R other:=by
  rw [actualOldRegisteredPhysicalBranchFromWholeSite_admissible432,hMatch,and_true]

end
end Step17Source.Occupied.Marked
