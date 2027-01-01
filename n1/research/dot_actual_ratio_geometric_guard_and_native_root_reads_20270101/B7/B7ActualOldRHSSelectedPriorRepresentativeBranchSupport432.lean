import B7ActualOldChosenProvenanceAssignedRareSupport432
import B7ActualOldProvenanceBranchRareIntegratedPrice432
import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldLaterSelectedGroupPrice432
import ActualOldOccupiedGuardedPriorBasisPrice432
import ActualOldLaterSelectedPhysicalRoleOutputWeight432

/-! Direct literal per-provenance prior companion support
receipt for the original branch-specific positive integration.
Same actual Rcopy, Prior0, chosen rare variant and selected
whole-site allowed mask. The older exact assigned term is
zero off the actual deduplicated positive branch event.
Source-only. -/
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
variable (roles:List Role)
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


variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)



variable (pAllowed:Finset Mark→List (Finset Mark×Finset Mark)→
    ∀j:Fin Lw.count,∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→
      List (Basis×Basis)→Bool)



/-- Actual raw held A and full selected inherited source
are the same as in the direct RHS symmetric/Scl terminal.
The representative table is given per original provenance
branch. Whole selected role membership is required only
on the actual allowed branch. -/
variable {ι RR:Type}[Fintype ι][DecidableEq ι][Fintype RR]
variable (Held:ActualOrdinaryHeldPhysicalCoordinates N ι RR)
local notation "Used"=>Held.used
variable (chart:(Used→ℝ)→Chart)
local notation "Copy"=>Σe:E,Fin (mult (.inl e))
variable (Prior0:∀j:Fin Lw.count,∀A C:Basis,
  ActualOldLaterInheritedWickAssignment432 W0 A C→List(Basis×Basis)→(Used→ℝ)→Prior)
variable (rareCopies:∀j:Fin Lw.count,∀A C:Basis,
  ActualOldLaterInheritedWickAssignment432 W0 A C→List(Basis×Basis)→Finset Copy)
variable (Rcopy:∀j A C d bs,ActualOldRareSelectedRead432 Held (O:=rareCopies j A C d bs))
variable (χrare:Link N.val→ℝ→ℝ)(threshold:ℝ)
variable (plateau:∀j A C d bs z,∀o:rareCopies j A C d bs,∀e∈(Rcopy j A C d bs).args o,
  actualOldOccupiedUsedNoiseRadius432 Held z e<threshold→
    actualOldRareProfile432 Held χrare z e=1)
variable (I0:Finset Mark)(cs0:List(Finset Mark×Finset Mark))
variable (hRoles:∀j A C d bs,allowed I0 cs0 j A C d && pAllowed I0 cs0 j A C d bs=true→
  ∀e∈rareCopies j A C d bs,(.inl e:Role)∈roles)
/-- Same prior numerical family on the actual Used chart with
literal representative already paid inside oldE. The actual
chart must represent the given Used vector (no extrapolation
from an independent symbolic chart). -/
variable (T:∀j:Fin Lw.count,∀A C:Basis,
    ActualOldLaterInheritedWickAssignment432 W0 A C→List (Basis×Basis)→Chart→Prior)
variable (hT:∀j A C d bs z,T j A C d bs (chart z)=
  actualOldPriorRareSelected432 Held χrare (rareCopies j A C d bs) (Rcopy j A C d bs)
    (Prior0 j A C d bs z) z)

theorem actualOldRHSSelectedPriorRepresentativeBranchSupport432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (out:Finset Out)(j:Fin Lw.count)(A C:Basis)
    (d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Basis×Basis))(z:Used→ℝ)
    (hn:¬actualOldChosenPriorRareLive432 Held (rareCopies j A C d bs) (Rcopy j A C d bs) threshold z):
    (if allowed I0 cs0 j A C d && pAllowed I0 cs0 j A C d bs then
      actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
        odd h divisor V I0 cs0 out j A C d bs (chart z) else 0)=0:=by
  apply actualOldLaterProvenanceAllowedReadZero432 D SLog mult roles W0 W agree ho hc Lw
    allowed T pAllowed odd h divisor V I0 cs0 out j A C d bs (chart z)
  intro ha
  rw [hT]
  exact actualOldChosenPriorRareZeroOutside432 Held D SLog mult roles
    (rareCopies j A C d bs) (Rcopy j A C d bs) χrare (Prior0 j A C d bs z)
    (hRoles j A C d bs ha) threshold
    (plateau j A C d bs) odd z I0 cs0 A bs hn

end
end Step17Source.Occupied.Marked
