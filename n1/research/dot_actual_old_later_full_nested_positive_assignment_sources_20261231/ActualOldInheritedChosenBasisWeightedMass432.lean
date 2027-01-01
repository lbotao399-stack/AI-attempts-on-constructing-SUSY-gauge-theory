import ActualOldPositiveExteriorWeightedRadius432

/-! Actual numbered inherited exterior subset-tree common
weighted mass. Every original occurrence pays its own
physical input radius ρ once, even when marked subsets
are disjoint but canonical output basis collides. -/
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

theorem actualOldInheritedChosenBasisPrice_weightedMass432
    (ρ:ℝ)(hρ:0≤ρ)(p:List (Finset Mark→Basis→ℝ))
    (hp:∀F∈p,∀I A,0≤F I A)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark)):
    (∑A:Basis,ρ^A.card*actualOldInheritedChosenBasisPrice432 p S cs A)≤
      actualOldPositivePartitionChoice432 (p.map (fun F I=>∑A:Basis,ρ^A.card*F I A)) S cs:=by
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
      · refine (actualOldPositiveExteriorBasisProduct_weightedMass432 ρ hρ _ _ (hp F (by simp) ij.1)
          (actualOldInheritedChosenBasisPrice_nonneg432 rest (fun G hG=>hp G (by simp [hG])) ij.2 cs)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (ih (fun G hG=>hp G (by simp [hG])) ij.2 cs) (Finset.sum_nonneg fun A _=>mul_nonneg (pow_nonneg hρ _) (hp F (by simp) ij.1 A))
      · simp

end
end Step17Source.Occupied.Marked
