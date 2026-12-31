import ActualOldCompleteMergedKPathAssignment432
import ActualOldTransportedOneAssignmentWeight432

/-! Physical STARTUP/raw-birth has two different roles of h:
the original normalized raw marked source itself (e.g. 1/(h t)),
and the artificial exterior letter-weight of the current Wick
read. Removing output h weights must keep the physical raw
mark's own h FIXED. Do not set h=1 in the whole raw-birth scalar.
One genuine merged K branch and complete structural assignment;
this equality holds before a selected assignment mask. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x))
variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)
variable (W0 W:ActualOldResolvedWick432 N M Read)
variable (agree:Read→Prop)
variable (ho:ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M W).reads agree)
variable (hc:ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M W).reads agree)
local notation "key" => actualOldCompleteMarkedKey432 D R B

/-- Same physical raw-birth scalar with hPhys from the original
normalization, same whole final merged K and real structural
comparison branch. Only the exterior weight is removed. -/
def actualOldFirstRawBirthUnweightedVector432
    (β hPhys t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read))(d0:ℂ)
    (V:OldInheritedExt432 M.val)
    (d:ActualOldCompleteChosenAssignment432 D R B W0):OldInheritedExt432 M.val:=
  actualOldCompleteMergedKPathScalar432 D R B T β hPhys t U α
    oldScalar optionalScalar baseK J regions d0 •
    (V*actualPathAssignmentVector key
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank 1
      (actualPhysicalAssignmentTransport432 key ho hc d))

/-- Exact original weighted startup raw-birth coefficient on
one chosen actual assignment equals the output weight of the
raw coefficient with its physical mark normalization intact. -/
theorem actualOldFirstRawBirthPhysicalWeight432
    (β hPhys t:ℝ)(hh:0<hPhys)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read))(d0:ℂ)
    (V:OldInheritedExt432 M.val)
    (d:ActualOldCompleteChosenAssignment432 D R B W0):
    actualOldCompleteMergedKPathVector432 D R B W T β hPhys t U α
      oldScalar optionalScalar baseK J regions d0
      (actualExteriorLetterWeightMap (hPhys:ℂ) V)
      (actualPhysicalAssignmentTransport432 key ho hc d)=
    actualExteriorLetterWeightMap (hPhys:ℂ)
      (actualOldFirstRawBirthUnweightedVector432 D R B T W0 W agree ho hc
        β hPhys t U α oldScalar optionalScalar baseK J regions d0 V d):=by
  let f:=actualOldCompleteMergedKPathScalar432 D R B T β hPhys t U α
    oldScalar optionalScalar baseK J regions d0
  let n:=((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
      (B.comparisonBasis.sort (·≤·))).length)
  let Vw:=fun a:ℝ=>actualPathAssignmentVector key
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank a
      (actualPhysicalAssignmentTransport432 key ho hc d)
  change ((hPhys:ℂ)^n*f) •
    (actualExteriorLetterWeightMap (hPhys:ℂ) V*Vw hPhys)=
      actualExteriorLetterWeightMap (hPhys:ℂ) (f • (V*Vw 1))
  have hv:(hPhys:ℂ)^n • Vw hPhys=
      actualExteriorLetterWeightMap (hPhys:ℂ) (Vw 1):=
    actualOldTransportedOneAssignment_weight432 key ho hc hPhys hh d
  calc
    _=f • (actualExteriorLetterWeightMap (hPhys:ℂ) V*((hPhys:ℂ)^n • Vw hPhys)):=by
      rw [mul_smul_comm,smul_smul,mul_comm]
    _=_:=by rw [hv,map_smul,map_mul]

theorem actualOldFirstRawBirthBasisWeight432
    (β hPhys t:ℝ)(hh:0<hPhys)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read))(d0:ℂ)
    (V:OldInheritedExt432 M.val)
    (d:ActualOldCompleteChosenAssignment432 D R B W0)(out:Finset (SignedSlot (Slot M.val))):
    actualOutputCoefficient out
      (actualOldCompleteMergedKPathVector432 D R B W T β hPhys t U α
        oldScalar optionalScalar baseK J regions d0
        (actualExteriorLetterWeightMap (hPhys:ℂ) V)
        (actualPhysicalAssignmentTransport432 key ho hc d))=
      (hPhys:ℂ)^out.card*actualOutputCoefficient out
        (actualOldFirstRawBirthUnweightedVector432 D R B T W0 W agree ho hc
          β hPhys t U α oldScalar optionalScalar baseK J regions d0 V d):=by
  rw [actualOldFirstRawBirthPhysicalWeight432 D R B T W0 W agree ho hc
    β hPhys t hh U α oldScalar optionalScalar baseK J regions d0 V d,
    actualExteriorLetterWeightCoeff]

end
end Step17Source.Occupied.Marked
