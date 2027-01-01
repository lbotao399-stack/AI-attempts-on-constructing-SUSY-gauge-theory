import ActualOldExternalMarkedBankCharge432
import ActualOldInheritedChosenBasisProvenance432
import ActualOldNativeSelectedAssignmentCharge432

/-! Genuine old chosen basis provenance before eligibility:
each inherited numbered role contributes precisely the
sum of charges of its own external mark subset. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948 OriginalActualCompletePathMatrix948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

theorem actualOldInheritedChosenProvenanceCharge432(odd:Mark→Bool)(q:Mark→ZMod 4)
    (w:List (Finset Mark→Ext))(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis))
    (hW:∀F∈w,actualOldMarkedBankGrade432 q actualOldSignedCharge432 F)
    (hn:actualOldInheritedChosenProvenance432 odd w S cs A bs≠0):
    ∑i∈A,actualOldSignedCharge432 i=∑i∈S,q i:=by
  classical
  induction w generalizing S cs A bs with
  | nil=>
    cases cs <;> cases bs <;> simp [actualOldInheritedChosenProvenance432] at hn
    obtain ⟨rfl,rfl⟩:=hn
    simp
  | cons F rest ih=>
    cases cs with
    | nil=>simp [actualOldInheritedChosenProvenance432] at hn
    | cons ij cs=>
      cases bs with
      | nil=>simp [actualOldInheritedChosenProvenance432] at hn
      | cons bc bs=>
        rcases ij with ⟨I,J⟩
        rcases bc with ⟨B,C⟩
        by_cases h:Disjoint I J∧I∪J=S
        · have hB:actualOutputCoefficient B (F I)≠0:=by
            intro hz;exact hn (by simp [actualOldInheritedChosenProvenance432,h,hz])
          have hC:actualOldInheritedChosenProvenance432 odd rest J cs C bs≠0:=by
            intro hz;exact hn (by simp [actualOldInheritedChosenProvenance432,h,hz])
          have hA:actualOutputCoefficient A (actualOutputBasis B*actualOutputBasis C)≠0:=by
            intro hz;exact hn (by simp [actualOldInheritedChosenProvenance432,h,hz])
          have hqB: (∑i∈B,actualOldSignedCharge432 i)=∑i∈I,q i:=
            hW F (by simp) I B hB
          have hqC:=ih J cs C bs (fun G hg=>hW G (by simp [hg])) hC
          rw [actualOldCanonicalBasisProductCharge432 actualOldSignedCharge432 B C A hA,hqB,hqC,
            ←Finset.sum_union h.1,h.2]
        · simp [actualOldInheritedChosenProvenance432,h] at hn

end
end Step17Source.Occupied.Marked
