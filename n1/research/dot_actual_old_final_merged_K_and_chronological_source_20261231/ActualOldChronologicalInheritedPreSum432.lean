import ActualOldChronologicalInheritedExterior432

/-! Subsequent old chronology: one chosen external label
partition per actual numbered incoming occurrence, before
the signed inherited product and next Wick basis read. The
real external Koszul factor and all overlap masks are from
the original evaluated product. No factorization of physical
law or scalarization of nonconstant inherited E/K. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]

/-- A literal selected contribution from the actual external
label product. Overlap invalidates the whole actual term;
two repeated marks are not independently averaged. -/
def actualOldChronologicalInheritedSplit432(odd:Mark→Bool)
    (F G:Finset Mark→OldInheritedExt432 N.val)(I J S:Finset Mark):
    OldInheritedExt432 N.val:=
  if Disjoint I J ∧ I∪J=S then
    actualExternalProductSign odd I J • (F I*G J) else 0

theorem actualOldChronologicalInheritedSplit_exact432(odd:Mark→Bool)
    (F G:Finset Mark→OldInheritedExt432 N.val)(S:Finset Mark):
    actualEvaluatedExternalProduct odd F G S=
      ∑I:Finset Mark,∑J:Finset Mark,actualOldChronologicalInheritedSplit432 odd F G I J S:=rfl

/-- Chosen subset split tree for the literal ordered incoming
list, including the actual empty-bank terminal. Each node
is one distinct original occurrence (even equal coefficient
values in different copies are not identified). -/
def actualOldChronologicalInheritedChoice432(odd:Mark→Bool):
    List (Finset Mark→OldInheritedExt432 N.val)→Finset Mark→List (Finset Mark×Finset Mark)→OldInheritedExt432 N.val
  | [],S,[]=>if S=∅ then 1 else 0
  | [],_,_::_=>0
  | _::_,_,[]=>0
  | F::rest,S,(I,J)::choices=>
    if Disjoint I J ∧ I∪J=S then
      actualExternalProductSign odd I J •
        (F I*actualOldChronologicalInheritedChoice432 odd rest J choices) else 0

/-- The actual fixed-number subset roster includes every
possible split at each occurrence. Invalid exact external
masks remain zero, not deleted on numerical inspection. -/
def actualOldChronologicalInheritedChoiceRoster432 :
    ℕ→List (List (Finset Mark×Finset Mark))
  | 0=>[[]]
  | r+1=>(Finset.univ:Finset (Finset Mark×Finset Mark)).toList.flatMap
    (fun ij=>(actualOldChronologicalInheritedChoiceRoster432 r).map (List.cons ij))

theorem actualOldChronologicalInheritedChoiceSumEq432(odd:Mark→Bool)
    (w:List (Finset Mark→OldInheritedExt432 N.val))(S:Finset Mark):
    actualOldChronologicalInheritedProduct432 odd w S=
      ((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) w.length).map
        (actualOldChronologicalInheritedChoice432 odd w S)).sum:=by
  classical
  induction w generalizing S with
  | nil=>simp [actualOldChronologicalInheritedProduct432,
      actualOldChronologicalInheritedChoiceRoster432,actualOldChronologicalInheritedChoice432]
  | cons F rest ih=>
    simp only [actualOldChronologicalInheritedProduct432,actualEvaluatedExternalProduct,
      List.length_cons,actualOldChronologicalInheritedChoiceRoster432,
      List.map_flatMap,List.sum_flatten,List.map_map]
    rw [←Fintype.sum_prod_type]
    rw [←Finset.sum_toList]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ij _
    rw [ih ij.2]
    by_cases h:Disjoint ij.1 ij.2 ∧ ij.1∪ij.2=S
    · let cs:=actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) rest.length
      have hlin:actualExternalProductSign odd ij.1 ij.2 •
          (F ij.1*((cs.map (actualOldChronologicalInheritedChoice432 odd rest ij.2)).sum))=
          (cs.map (fun c=>actualExternalProductSign odd ij.1 ij.2 •
            (F ij.1*actualOldChronologicalInheritedChoice432 odd rest ij.2 c))).sum:=by
        induction cs with
        | nil=>simp
        | cons c cs hc=>simp [List.map_cons,List.sum_cons,mul_add,smul_add,hc]
      simpa [actualOldChronologicalInheritedChoice432,h,cs] using hlin
    · simp [actualOldChronologicalInheritedChoice432,h]

end
end Step17Source.Occupied.Marked
