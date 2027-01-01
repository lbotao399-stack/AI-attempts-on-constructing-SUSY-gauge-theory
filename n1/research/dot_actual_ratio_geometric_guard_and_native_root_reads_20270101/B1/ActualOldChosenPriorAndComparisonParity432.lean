import ActualOldSelectedAssignmentTotalParity432
import ActualOldInheritedChosenBasisProvenance432
import ActualComparisonCanonicalCAR432

/-! Every actual numbered old role has the physical parity
of its own external subset (the original even total source
condition). Its CHOSEN basis provenance, with original
square-zero external split and collision read, then has the
same parity before any provenance-specific selection.
Actual comparison symbol is the WHOLE CAR word, whose
pair removals preserve the original raw word parity.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualWickOrderedRecords851 XuGap.ActualWickGeneratedBase851
  XuGap.ActualWickPhysicalKey851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualRecordPathAssignments851
open OriginalActualThreeListArgumentMatrices948 OriginalActualCompletePathMatrix948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

theorem actualOldInheritedChosenProvenanceParity432(odd:Mark→Bool)
    (w:List (Finset Mark→Ext))(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis))
    (hW:∀F∈w,actualOldEvenTotalBank432 odd F)
    (hn:actualOldInheritedChosenProvenance432 odd w S cs A bs≠0):
    A.card%2=(actualOldOddMarkCount432 odd S)%2:=by
  classical
  induction w generalizing S cs A bs with
  | nil=>
    cases cs <;> cases bs <;> simp [actualOldInheritedChosenProvenance432] at hn
    obtain ⟨rfl,rfl⟩:=hn
    simp [actualOldOddMarkCount432]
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
          have hparB: B.card%2=(actualOldOddMarkCount432 odd I)%2:=
            hW F (by simp) I B hB
          have hparC:=ih J cs C bs (fun G hg=>hW G (by simp [hg])) hC
          rw [actualOldCanonicalBasisProductDegree432 B C A hA,Nat.add_mod,hparB,hparC,
            ←Nat.add_mod,←actualOldOddMarkCountUnion432 odd I J h.1,h.2]
        · simp [actualOldInheritedChosenProvenance432,h] at hn

theorem actualOldWholeComparisonSymbolParity432(w:List (SignedSlot (Slot N.val))):
    actualOldExteriorParity432 w.length (actualComparisonCanonicalSymbol w):=by
  rw [actualComparisonCanonicalSymbol_exact,←actualThreeListWickRecords]
  exact actualOldActualOrderedWickParity432 _ _ w

section ActualPath
variable {K Out:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j
theorem actualOldPathAssignmentVectorParity432(h:ℝ)(d:ActualPhysicalAssignment key O C):
    actualOldExteriorParity432 n (actualPathAssignmentVector key O C h d):=by
  intro out hn
  rw [actualPathAssignmentVector_coeff] at hn
  exact actualOldGeneratedPayloadParity432 _ _ _ _ _ _ hn
end ActualPath

end
end Step17Source.Occupied.Marked
