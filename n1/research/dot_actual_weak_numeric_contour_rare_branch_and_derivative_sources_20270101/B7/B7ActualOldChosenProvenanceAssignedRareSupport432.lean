import B7ActualOldChosenProvenanceRareZero432
import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldLaterSelectedGroupPrice432
import ActualOldOccupiedGuardedPriorBasisPrice432
import ActualOldLaterSelectedPhysicalRoleOutputWeight432

/-! Literal physical assigned provenance branch support. Apply
exact chosen-old zero from its actual rare representative to
the entire signed assigned CAR coefficient, with its true
allowed and pAllowed. No new amplitude. Source-only. -/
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



variable (T:∀j:Fin Lw.count,∀A C:Basis,
    ActualOldLaterInheritedWickAssignment432 W0 A C→List (Basis×Basis)→Chart→Prior)
variable (pAllowed:Finset Mark→List (Finset Mark×Finset Mark)→
    ∀j:Fin Lw.count,∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→
      List (Basis×Basis)→Bool)


/-- Exact assigned scalar read is zero if one original
chosen old convolution is zero. No new probability factor,
and no dependence on unselected global coefficients. -/
theorem actualOldLaterProvenanceAssignedReadZero432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis))(z:Chart)
    (hZero:actualOldInheritedChosenProvenance432 odd
      (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z))) I cs A bs=0):
    actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
      odd h divisor V I cs out j A C d bs z=0:=by
  simp [actualOldLaterProvenanceAssignedRead432,actualOldLaterProvenanceAssignedScalar432,
    hZero,actualOutputCoefficient]

/-- No need to assert hZero on a rejected provenance.
Its literal mask already makes it zero. This is the
termwise support event receiver for the actual integration. -/
theorem actualOldLaterProvenanceAllowedReadZero432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis))(z:Chart)
    (hZero:allowed I cs j A C d && pAllowed I cs j A C d bs=true→
      actualOldInheritedChosenProvenance432 odd
        (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z))) I cs A bs=0):
    (if allowed I cs j A C d && pAllowed I cs j A C d bs then
      actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
        odd h divisor V I cs out j A C d bs z else 0)=0:=by
  by_cases hm:allowed I cs j A C d && pAllowed I cs j A C d bs=true
  · simp [hm,actualOldLaterProvenanceAssignedReadZero432 D SLog mult roles W0 W agree ho hc
      Lw T odd h divisor V I cs out j A C d bs z (hZero hm)]
  · simp [hm]

end
end Step17Source.Occupied.Marked
