import ActualOldSelectedCompleteReadUnion432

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
  XuGap.Sprint19 XuGap.ActualRepairReferenceCell851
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


variable (table:Finset Mark→List (Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→
    ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O)
variable (anchor:Key)(targetKeys:Finset Key)(targetSupport:Finset (NativeSite M.val))
local instance : DecidableEq Read:=Classical.decEq _
variable (targetReads:Finset Read)

variable (priorRead:Role→Finset Mark→List Read)
variable (graph contour guards:List Read)

/-- A literal actual assignment decoder: same current
transported physical d, true chosen old subsets, true
complete dressed word, selected postgraph and scalar path
reads, and original complete current guard list. -/
def actualOldLaterMaskAssignedRead432
    (z:Chart)(cs:List (Finset Mark×Finset Mark))(hcs:cs.length=roles.length)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C):
    List Read:=
  actualOldLaterPhysicalRoleAssignedReads432 D SLog mult (W z) roles priorRead cs hcs
    (Lw.word j z) graph contour guards A C
      (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
        (ho z) (hc z) d)

/-- The exact physical registry receipt identifies the table's
complete read list with the above literal assignment decoder.
On an actual accepted record, that very complete list belongs
to the one declared legal target support. -/
theorem actualOldLaterMaskAssignedRead_subset432
    (z:Chart)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(hcs:cs.length=roles.length)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (hMask:actualOldLaterActualComponentMask432 D SLog mult Bset Kset O L cutN W0 Lw table anchor
      targetKeys targetSupport targetReads I cs j A C d=true)
    (hRead:(table I cs j A C d).completeRead=
      actualOldLaterMaskAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
        priorRead graph contour guards z cs hcs j A C d):
    ∀v∈actualOldLaterMaskAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
        priorRead graph contour guards z cs hcs j A C d,v∈targetReads:=by
  rw [←hRead]
  exact actualOldLaterActualComponentMask_read432 D SLog mult Bset Kset O L cutN W0 Lw table anchor
    targetKeys targetSupport targetReads I cs j A C d hMask

/-- One original used coordinate support includes all physical
raw link colors from the LITERAL allowed current record,
together with its true explicit Gaussian window/row tests.
The declared target is valid only for the fixed actual
component; do not use an unrestricted global union. -/
theorem actualOldLaterMaskAssignedUsed_subset432
    {FineCell I0:Type}[Fintype I0][DecidableEq I0]
    (forest:ActualAuxiliaryForestPaths N.val)(CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (w:Windows I0 (Link N.val×Fin 3))
    (guard guardTarget:Finset (Link N.val))(hg:guard⊆guardTarget)
    (Z Ztarget:Finset I0)(hZ:Z⊆Ztarget)
    (z:Chart)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(hcs:cs.length=roles.length)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (hMask:actualOldLaterActualComponentMask432 D SLog mult Bset Kset O L cutN W0 Lw table anchor
      targetKeys targetSupport targetReads I cs j A C d=true)
    (hRead:(table I cs j A C d).completeRead=
      actualOldLaterMaskAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
        priorRead graph contour guards z cs hcs j A C d):
    actualOldComponentCoordinates432 w
      (ActualOldPhysicalRead432.fullRawSet
        (actualOldLaterMaskAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
          priorRead graph contour guards z cs hcs j A C d) forest CF guard) Z⊆
      actualOldComponentCoordinates432 w
        (actualOldSelectedDeclaredRaw432 targetReads forest CF guardTarget) Ztarget:=by
  apply actualOldComponentCoordinates_mono432 _ _ _ _ _ _ hZ
  exact actualOldSelectedDeclaredRaw_contains432 _ _ _ _ _ _
    (actualOldLaterMaskAssignedRead_subset432 D SLog mult roles W0 W agree ho hc Lw
      Bset Kset O L cutN table anchor targetKeys targetSupport targetReads
      priorRead graph contour guards z I cs hcs j A C d hMask hRead) hg

end
end Step17Source.Occupied.Marked
