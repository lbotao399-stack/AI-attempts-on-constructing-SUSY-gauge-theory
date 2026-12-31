import ActualOldLaterSelectedPhysicalRoleOutputBasisBank432
import ActualOldOrdinaryProjectedGraphAdapter432

/-! Construct a common NEXT OUTPUT-basis bank for one
complete original selected finite later physical role roster.
No startup owner-fiber for previously emitted K is assumed. The
input prior prices are per genuine occurrence, mark subset
and basis; the whole comparison word shape and graph basis
prices are common. This is an explicit source bank before
the actual connected support/root and integration prices. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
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

/-- ACTUAL finite branch table. The actual original source
fills every complete decorated read, including the d-dependent
send/accept/path joins, true seed/read/guard/hard decisions.
Admissible carries the genuine remaining structural decisions,
not a test of a numerical output. The complete branch table
represents the same global selected key roster. -/
structure ActualOldLaterRegisteredBranchTable432 where
  decorated:Key→ActualOrdinaryDecoratedRead N.val M.val
  completeRead:List Read
  admissible:Prop

variable (table:Finset Mark→List (Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→
    ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O)
variable (anchor:Key)(targetKeys:Finset Key)(targetSupport:Finset (NativeSite M.val))
variable (targetReads:Finset Read)

def actualOldLaterBranchComponent432
    (t:ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O):
    ActualPhysicalComponent N M L cutN Bank
      (fun v=>actualOldOrdinaryProjectedGraphAdapter432 cutN (t.decorated v)):=
  actualPhysicalComponentOf N M L cutN Bank
    (fun v=>actualOldOrdinaryProjectedGraphAdapter432 cutN (t.decorated v)) anchor

/-- Exact fixed component matching AFTER the true complete
path decoration, BEFORE numerical Wick coefficient read.
The target read set is the actual declared common support
for this fixed selected component (otherwise use separate
branch records). No output/basis nonzero test. -/
def actualOldLaterBranchAdmissible432
    (t:ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O):Prop:=
  t.admissible ∧
    (actualOldLaterBranchComponent432 D SLog mult Bset Kset O L cutN anchor t).1=targetKeys ∧
    actualSelectedGasComponentSupport N M L cutN Bank
      (fun v=>actualOldOrdinaryProjectedGraphAdapter432 cutN (t.decorated v)) targetKeys=targetSupport ∧
    ∀r∈t.completeRead,r∈targetReads

def actualOldLaterActualComponentMask432:
    ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw:=by
  classical
  exact fun I cs j A C d=>
    if actualOldLaterBranchAdmissible432 D SLog mult Bset Kset O L cutN anchor targetKeys
      targetSupport targetReads (table I cs j A C d) then true else false

theorem actualOldLaterActualComponentMask_read432
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)(A C:Basis)
    (d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (h:actualOldLaterActualComponentMask432 D SLog mult Bset Kset O L cutN W0 Lw table anchor
      targetKeys targetSupport targetReads I cs j A C d=true):
    ∀r∈(table I cs j A C d).completeRead,r∈targetReads:=by
  classical
  unfold actualOldLaterActualComponentMask432 at h
  by_cases ha:actualOldLaterBranchAdmissible432 D SLog mult Bset Kset O L cutN anchor targetKeys
      targetSupport targetReads (table I cs j A C d)
  · exact ha.2.2.2
  · simp [ha] at h

end
end Step17Source.Occupied.Marked
