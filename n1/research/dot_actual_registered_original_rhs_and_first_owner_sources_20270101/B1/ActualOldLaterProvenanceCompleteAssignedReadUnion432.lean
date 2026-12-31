import ActualOldLaterProvenanceCompleteAssignedRead432

/-! Exact provenance-specific complete assigned read. The per-role
source sees its actual chosen external subset and own canonical basis,
and actual current d decorations; raw and explicit Z union precedes
one Used marginal. No dropping negative or zero coefficient reads. -/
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



local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O
variable (table:Finset Mark→List (Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→List (Basis×Basis)→Table)
variable (anchor:Key)(targetKeys:Finset Key)(targetSupport:Finset (NativeSite M.val))
local instance : DecidableEq Read:=Classical.decEq _
variable (targetReads:Finset Read)


/-- Membership is sufficient for graph-local attachment: a
sender may also carry the same target slot query already
registered at the receiving owner, or key-local ordering
may differ from numerical read order. Ordered lists remain
intact on both sides. No false equality or dedup of physical
occurrences is needed for the Used coordinate inclusion. -/
theorem actualOldLaterProvenanceMaskAssignedRead_subset_of_union432
    (z:Chart)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(hcs:cs.length=roles.length)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis))(hbs:bs.length=roles.length)
    (priorRead:Role→Finset Mark→Basis→List Read)(graph contour guards:List Read)
    (hMask:actualOldLaterProvenanceFullComponentMask432 D SLog mult roles W0 Lw Bset Kset O L cutN
      table anchor targetKeys targetSupport targetReads I cs j A C d bs=true)
    (hRead:∀v∈actualOldLaterProvenanceMaskAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
        z cs hcs j A C d bs hbs priorRead graph contour guards,
        v∈(table I cs j A C d bs).completeRead):
    ∀v∈actualOldLaterProvenanceMaskAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
      z cs hcs j A C d bs hbs priorRead graph contour guards,v∈targetReads:=by
  intro v hv
  exact (actualOldLaterProvenanceFullComponentMask_read432 D SLog mult roles W0 Lw Bset Kset O L cutN
    table anchor targetKeys targetSupport targetReads I cs j A C d bs hMask).2.2 v (hRead v hv)

end
end Step17Source.Occupied.Marked
