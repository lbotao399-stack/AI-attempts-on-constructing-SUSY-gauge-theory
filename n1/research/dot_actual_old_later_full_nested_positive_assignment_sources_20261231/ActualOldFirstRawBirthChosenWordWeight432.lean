import ActualOldFirstRawBirthSeparatedWeight432
import ActualOldDuhamelReadWordExpansion432

/-! True startup-birth chosen complete Duhamel word, no dense
comparison coefficient before the component/assignment mask.
Keep original physical normalized raw mark hPhys in scalar;
remove only output exterior letter weighting. One actual final
merged K value, original numbered E/optional, actual raw field
order and one selected complete comparison term. -/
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
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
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

/-- Same original physical scalar as actualOldCompleteMergedKPathScalar,
but the one chosen whole raw Duhamel word is read once before
current selected component/Wick assignment expansion. The existing
full final K base remains whole, not factored over startup owners. -/
def actualOldFirstRawBirthChosenWordScalar432
    (β hPhys t:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ):ℂ:=
  actualOldCompleteRawMarkLocal432 β hPhys t U α B.mark*
    B.rawSign*Complex.I^(actualOldCompleteRawMarkWord432 B.mark++B.follower).length*
    (R.oldE.map (fun e=>oldScalar e.1)).prod*(R.optionalS.map optionalScalar).prod*
    actualOutputCoefficient B.oldBasis
      (actualOldMergedKProduct432 D T.roster U baseK (actualOldCompleteRawMarkReplacement432 U B.mark))*
    actualOutputCoefficient B.comparisonBasis
      (u.term.1 • actualComparisonCanonicalSymbol u.term.2)*d0

/-- Exact actual chosen assignment with separate physical birth
normalization and current Wick h. hW=1 removes only exterior
output weights, not the original normalized mark coefficient. -/
def actualOldFirstRawBirthChosenWordVector432
    (β hPhys t hW:ℝ)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ)
    (V:OldInheritedExt432 M.val)
    (d:ActualOldCompleteChosenAssignment432 D R B W0):OldInheritedExt432 M.val:=
  ((hW:ℂ)^((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
    (B.comparisonBasis.sort (·≤·))).length)*
    actualOldFirstRawBirthChosenWordScalar432 D R B T β hPhys t U α
      oldScalar optionalScalar baseK u d0) •
    (V*actualPathAssignmentVector key
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank hW
      (actualPhysicalAssignmentTransport432 key ho hc d))

/-- Same physical marked source on the two evaluations. Valid
component admission is structural, so this per-assignment
identity holds even before selecting its actual mask. -/
theorem actualOldFirstRawBirthChosenWordWeight432
    (β hPhys t:ℝ)(hh:0<hPhys)(U:Config N.val)(α:Fin 2)
    (oldScalar:E→ℂ)(optionalScalar:S→ℂ)(baseK:K→OldInheritedExt432 N.val)
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ)
    (V:OldInheritedExt432 M.val)
    (d:ActualOldCompleteChosenAssignment432 D R B W0):
    actualOldFirstRawBirthChosenWordVector432 D R B T W0 W agree ho hc
      β hPhys t hPhys U α oldScalar optionalScalar baseK u d0
      (actualExteriorLetterWeightMap (hPhys:ℂ) V) d=
    actualExteriorLetterWeightMap (hPhys:ℂ)
      (actualOldFirstRawBirthChosenWordVector432 D R B T W0 W agree ho hc
        β hPhys t 1 U α oldScalar optionalScalar baseK u d0 V d):=by
  let f:=actualOldFirstRawBirthChosenWordScalar432 D R B T β hPhys t U α
    oldScalar optionalScalar baseK u d0
  let n:=((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
      (B.comparisonBasis.sort (·≤·))).length)
  let Vw:=fun a:ℝ=>actualPathAssignmentVector key
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank a
      (actualPhysicalAssignmentTransport432 key ho hc d)
  unfold actualOldFirstRawBirthChosenWordVector432
  simp only [Real.cast_one,one_pow,one_mul]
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

/-- Complete read of this literal chosen whole word and actual
current assignment: all original raw mark, old-numbered/K,
follower, guard and post-Wick sources retained. -/
def actualOldFirstRawBirthChosenWordReads432
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(graph contour:List Read)
    (d:ActualOldCompleteChosenAssignment432 D R B W0):List Read:=
  actualCompleteMarkedAssignmentReads432 key
    (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank
    (actualOldResolvedOpen432 N M W).reads (actualOldResolvedPair432 N M W).reads
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432
    (((actualOldCompleteRawMarkReads432 B.mark).toList.map ActualOldPhysicalRead432.raw)++
      [.fineSite x]++B.followerRead)
    ((R.oldE.flatMap R.oldERead)++(R.optionalS.flatMap R.optionalRead)++(T.roster.keys.flatMap T.reads))
    u.reads graph contour R.guardReads
    (actualPhysicalAssignmentTransport432 key ho hc d)

end
end Step17Source.Occupied.Marked
