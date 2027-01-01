import ActualOldLaterStructuralComponentMask432
import ActualOldRegisteredPhysicalBranchFromWholeSite432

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

/-! Compare the fixed original admissibility after authentic graph
projection. The literal complete read sets of colour lifts need
not be equal: explicit Z may carry distinct colour. Each original
branch is checked against its own actual declared reads, and the
common principal saturation is only used later for integration. -/
local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult Bset Kset O
variable (anchor:Key)(targetKeys:Finset Key)(targetSupport:Finset (NativeSite M.val))
variable (r s:Table)(tr ts:Finset Read)

/-- The original component mask is equal on genuinely matched
whole-site lifts when the actual projected component support is
the same and each branch supplies its own complete read receipt.
No equality of differently colour-addressed Z tokens is required. -/
theorem actualOldLaterWholeSiteBranchAdmissibleCongr432
    (hAd:r.admissible↔s.admissible)
    (hKeys:(actualOldLaterBranchComponent432 D SLog mult Bset Kset O L cutN anchor r).1=
      (actualOldLaterBranchComponent432 D SLog mult Bset Kset O L cutN anchor s).1)
    (hSupp:actualSelectedGasComponentSupport N M L cutN Bank
      (fun v=>actualOldOrdinaryProjectedGraphAdapter432 cutN (r.decorated v)) targetKeys=
      actualSelectedGasComponentSupport N M L cutN Bank
      (fun v=>actualOldOrdinaryProjectedGraphAdapter432 cutN (s.decorated v)) targetKeys)
    (hr:∀v∈r.completeRead,v∈tr)(hs:∀v∈s.completeRead,v∈ts):
    actualOldLaterBranchAdmissible432 D SLog mult Bset Kset O L cutN anchor targetKeys
      targetSupport tr r↔
    actualOldLaterBranchAdmissible432 D SLog mult Bset Kset O L cutN anchor targetKeys
      targetSupport ts s:=by
  unfold actualOldLaterBranchAdmissible432
  rw [hAd,hKeys,hSupp]
  simp [hr,hs]
/-- Literal common projected physical support of every unchanged
numbered selected record implies the exact original graph and
component receipts. Distinct raw/explicit-Z read tokens are kept;
they are never replaced by this physical support equality. -/
theorem actualOldLaterWholeSiteBranchAdmissibleOfPhysicalSupport432
    (hAd:r.admissible↔s.admissible)
    (hPhysical:∀v:Key,
      ordinaryOutputCompleteSupport L (r.decorated v)=
      ordinaryOutputCompleteSupport L (s.decorated v))
    (hr:∀v∈r.completeRead,v∈tr)(hs:∀v∈s.completeRead,v∈ts):
    actualOldLaterBranchAdmissible432 D SLog mult Bset Kset O L cutN anchor targetKeys
      targetSupport tr r↔
    actualOldLaterBranchAdmissible432 D SLog mult Bset Kset O L cutN anchor targetKeys
      targetSupport ts s:=by
  have hSupport:∀v:Key,
      projectedDecoratedSupport N M L cutN (actualOldOrdinaryProjectedGraphAdapter432 cutN (r.decorated v))=
      projectedDecoratedSupport N M L cutN (actualOldOrdinaryProjectedGraphAdapter432 cutN (s.decorated v)):=by
    intro v
    rw [actualOldOrdinaryProjectedGraphAdapter_support432,
      actualOldOrdinaryProjectedGraphAdapter_support432,hPhysical]
  have hGraph:actualProjectedDecoratedComponents N M L cutN
      (fun v:Key=>actualOldOrdinaryProjectedGraphAdapter432 cutN (r.decorated v))=
      actualProjectedDecoratedComponents N M L cutN
      (fun v:Key=>actualOldOrdinaryProjectedGraphAdapter432 cutN (s.decorated v)):=by
    unfold actualProjectedDecoratedComponents
    rw [funext hSupport]
  apply actualOldLaterWholeSiteBranchAdmissibleCongr432 D SLog mult Bset Kset O L cutN
    anchor targetKeys targetSupport r s tr ts hAd _ _ hr hs
  · change actualSelectedGasComponent N M L cutN Bank
      (fun v:Key=>actualOldOrdinaryProjectedGraphAdapter432 cutN (r.decorated v)) anchor=
      actualSelectedGasComponent N M L cutN Bank
      (fun v:Key=>actualOldOrdinaryProjectedGraphAdapter432 cutN (s.decorated v)) anchor
    ext v
    rw [actualSelectedGasComponent_mem,actualSelectedGasComponent_mem,hGraph]
  · unfold actualSelectedGasComponentSupport
    rw [funext hSupport]
end
end Step17Source.Occupied.Marked
