import ActualOldLaterPhysicalRoleOutputBasisBank432
import ActualOldTransportedAssignmentSumWeight432

/-! Actual complete selected next signed basis read at one
fixed chart. The h^input normalized Wick and actual h²
postgraph are an output letter weight, not a physical
coefficient to be fed raw into a subsequent stage.
All positive assigned source estimates remain prior to
this signed algebraic reconstruction. -/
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


theorem actualOldLaterPhysicalRoleOutputBasisRead_weight432
    (odd:Mark→Bool)(h:ℝ)(hh:0<h)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(out:Finset Out)(z:Chart):
    actualOldLaterPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw odd h divisor
      (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) I out z=
      (h:ℂ)^out.card*actualOldLaterPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        odd 1 divisor Vg I out z:=by
  classical
  have hOne (cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)(A C:Basis):
      (∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
        actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
          (W z) (T z) roles odd I h cs (Lw.word j z) A C (divisor z)
          (actualExteriorLetterWeightMap (h:ℂ) (Vg z))
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho z) (hc z) d)))=
      (h:ℂ)^out.card*(∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
        actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
          (W z) (T z) roles odd I 1 cs (Lw.word j z) A C (divisor z) (Vg z)
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho z) (hc z) d))) :=by
    let key:=actualOldLaterInheritedThreeListKey432 A C
    let k:ℂ:=actualOutputCoefficient A
      (actualOldLaterPhysicalRoleChoice432 D SLog mult (T z) roles odd I cs)*
      actualOutputCoefficient C ((Lw.word j z).term.1 •
        actualComparisonCanonicalSymbol (Lw.word j z).term.2)*divisor z
    let V:=fun a:ℝ=>∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      actualPathAssignmentVector key (actualOldResolvedOpen432 N M (W z)).bank
        (actualOldResolvedPair432 N M (W z)).bank a
          (actualPhysicalAssignmentTransport432 key (ho z) (hc z) d)
    rw [←map_sum,←map_sum]
    unfold actualOldLaterPhysicalRoleAssignedVector432
    simp only [←Finset.smul_sum,←Finset.mul_sum,Real.cast_one,one_pow,one_mul]
    change actualOutputCoefficient out (((h:ℂ)^_ * k) •
      (actualExteriorLetterWeightMap (h:ℂ) (Vg z)*V h))=
      (h:ℂ)^out.card*actualOutputCoefficient out (k • (Vg z*V 1))
    have hw: (h:ℂ)^((actualOldThreeListWord [] (A.sort (·≤·)) (C.sort (·≤·))).length) • V h=
      actualExteriorLetterWeightMap (h:ℂ) (V 1):=
      actualOldTransportedAssignmentSum_weight432 key (ho z) (hc z) h hh
    have he:((h:ℂ)^((actualOldThreeListWord [] (A.sort (·≤·)) (C.sort (·≤·))).length)*k) •
      (actualExteriorLetterWeightMap (h:ℂ) (Vg z)*V h)=
      actualExteriorLetterWeightMap (h:ℂ) (k • (Vg z*V 1)):=by
      calc
        _=k • (actualExteriorLetterWeightMap (h:ℂ) (Vg z)*
          ((h:ℂ)^((actualOldThreeListWord [] (A.sort (·≤·)) (C.sort (·≤·))).length) • V h)):=by
          rw [mul_smul_comm,smul_smul,mul_comm]
        _=_:=by rw [hw,map_smul,map_mul]
    rw [he,actualExteriorLetterWeightCoeff]
  unfold actualOldLaterPhysicalRoleOutputBasisRead432
  induction (actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length) with
  | nil=>simp
  | cons cs css ih=>
    simp only [List.map_cons,List.sum_cons,mul_add,←ih]
    congr 1
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro C _
    exact hOne cs j A C

end
end Step17Source.Occupied.Marked
