import ActualOldPositiveExteriorBasisEnvelope432

/-! Actual chosen external old subset tree, common positive
basis envelope BEFORE the chart supremum. Every prior selected
old occurrence supplies a chart-independent price per genuine
external subset AND canonical physical basis, not merely an
L1 bound separately on each chart. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))

def actualOldInheritedChosenBasisPrice432 :
    List (Finset Mark→Basis→ℝ)→Finset Mark→List (Finset Mark×Finset Mark)→Basis→ℝ
  | [],S,[]=>fun A=>if S=∅ ∧ A=∅ then 1 else 0
  | [],_,_::_=>fun _=>0
  | _::_,_,[]=>fun _=>0
  | F::rest,S,(I,J)::choices=>if Disjoint I J∧I∪J=S then
      actualOldPositiveExteriorBasisProduct432 (F I)
        (actualOldInheritedChosenBasisPrice432 rest J choices) else fun _=>0

theorem actualOldInheritedChosenBasisPrice_nonneg432
    (p:List (Finset Mark→Basis→ℝ))
    (hp:∀F∈p,∀I A,0≤F I A)(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis):
    0≤actualOldInheritedChosenBasisPrice432 p S cs A:=by
  classical
  induction p generalizing S cs with
  | nil=>cases cs <;> simp [actualOldInheritedChosenBasisPrice432] <;> positivity
  | cons F rest ih=>
    cases cs with
    | nil=>simp [actualOldInheritedChosenBasisPrice432]
    | cons ij cs=>
      simp only [actualOldInheritedChosenBasisPrice432]
      split
      · exact actualOldPositiveExteriorBasisProduct_nonneg432 _ _ (hp F (by simp) ij.1)
          (fun A=>ih (fun G hG=>hp G (by simp [hG])) ij.2 cs A) A
      · norm_num

theorem actualOldInheritedChosenBasisPrice_bound432(odd:Mark→Bool)
    (w:List (Finset Mark→OldInheritedExt432 N.val))
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=w.length)
    (hp:∀i:Fin w.length,∀I:Finset Mark,∀A:Basis,
      ‖actualOutputCoefficient A (w.get i I)‖≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ I A)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis):
    ‖actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd w S cs)‖≤
      actualOldInheritedChosenBasisPrice432 p S cs A:=by
  classical
  induction w generalizing p S cs A with
  | nil=>
    have hp0:p=[]:=List.length_eq_zero_iff.mp (by simpa using hlen)
    subst p
    cases cs with
    | nil=>
      have h1:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:OldInheritedExt432 N.val):=by
        simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
      by_cases h:S=∅ <;> simp [actualOldChronologicalInheritedChoice432,
        actualOldInheritedChosenBasisPrice432,h,←h1,actualOutputCoefficient]
    | cons q qs=>simp [actualOldChronologicalInheritedChoice432,actualOldInheritedChosenBasisPrice432]
  | cons F rest ih=>
    cases p with
    | nil=>simp at hlen
    | cons q ps=>
      cases cs with
      | nil=>simp [actualOldChronologicalInheritedChoice432,actualOldInheritedChosenBasisPrice432]
      | cons ij cs=>
        have hq:∀I A,‖actualOutputCoefficient A (F I)‖≤q I A:=by
          intro I A;simpa using hp ⟨0,by simp⟩ I A
        have hl:ps.length=rest.length:=by simpa using hlen
        have ht:∀i:Fin rest.length,∀I A,
            ‖actualOutputCoefficient A (rest.get i I)‖≤
              ps.get ⟨i.val,hl.symm ▸ i.isLt⟩ I A:=by
          intro i I A;simpa using hp i.succ I A
        simp only [actualOldChronologicalInheritedChoice432,actualOldInheritedChosenBasisPrice432]
        split
        · simp only [map_smul,smul_eq_mul,norm_mul,actualExternalProductSignNorm,one_mul]
          exact actualOldPositiveExteriorBasisProduct_bound432 _ _ _ _
            (hq ij.1) (fun A=>ih ps hl ht ij.2 cs A) A
        · simp

/-- Sum the common chart-wise per-basis envelope BEFORE the
signed coefficient. This fits the earlier actual positive
external chosen-tree mass using the sum of per-basis prices
for each genuine prior occurrence/subset. -/
theorem actualOldInheritedChosenBasisPrice_mass432
    (p:List (Finset Mark→Basis→ℝ))
    (hp:∀F∈p,∀I A,0≤F I A)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark)):
    (∑A:Basis,actualOldInheritedChosenBasisPrice432 p S cs A)≤
      actualOldPositivePartitionChoice432 (p.map (fun F I=>∑A:Basis,F I A)) S cs:=by
  classical
  induction p generalizing S cs with
  | nil=>
    cases cs with
    | nil=>
      by_cases h:S=∅
      · simp [actualOldInheritedChosenBasisPrice432,actualOldPositivePartitionChoice432,h,
          Finset.sum_ite_eq']
      · simp [actualOldInheritedChosenBasisPrice432,actualOldPositivePartitionChoice432,h]
    | cons q qs=>simp [actualOldInheritedChosenBasisPrice432,actualOldPositivePartitionChoice432]
  | cons F rest ih=>
    cases cs with
    | nil=>simp [actualOldInheritedChosenBasisPrice432,actualOldPositivePartitionChoice432]
    | cons ij cs=>
      simp only [List.map_cons,actualOldInheritedChosenBasisPrice432,actualOldPositivePartitionChoice432]
      split
      · refine (actualOldPositiveExteriorBasisProduct_mass432 _ _ (hp F (by simp) ij.1)
          (actualOldInheritedChosenBasisPrice_nonneg432 rest (fun G hG=>hp G (by simp [hG])) ij.2 cs)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (ih (fun G hG=>hp G (by simp [hG])) ij.2 cs) (Finset.sum_nonneg fun A _=>hp F (by simp) ij.1 A)
      · simp

end
end Step17Source.Occupied.Marked
