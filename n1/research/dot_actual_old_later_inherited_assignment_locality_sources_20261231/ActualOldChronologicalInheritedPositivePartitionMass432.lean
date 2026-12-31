import ActualOldChronologicalInheritedNormRead432

/-! Positive external-label partition source BEFORE old
signed sum. The per-occurrence input price is the actual
complete positive assigned prior bank at its selected
mark subset. No squared partition multiplicity and no
per-output target count. This is one held-chart algebra,
not a factorization of physical expectation. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]

def actualOldPositiveExternalProduct432(F G:Finset Mark→ℝ)(S:Finset Mark):ℝ:=
  ∑I:Finset Mark,∑J:Finset Mark,if Disjoint I J∧I∪J=S then F I*G J else 0

def actualOldPositiveExternalNorm432(r:ℝ)(F:Finset Mark→ℝ):ℝ:=
  ∑I:Finset Mark,r^I.card*F I

theorem actualOldPositiveExternalNorm_mul_le432(r:ℝ)(hr:0≤r)
    (F G:Finset Mark→ℝ)(hF:∀I,0≤F I)(hG:∀J,0≤G J):
    actualOldPositiveExternalNorm432 r (actualOldPositiveExternalProduct432 F G)≤
      actualOldPositiveExternalNorm432 r F*actualOldPositiveExternalNorm432 r G:=by
  classical
  unfold actualOldPositiveExternalNorm432 actualOldPositiveExternalProduct432
  calc
    _=∑I:Finset Mark,∑J:Finset Mark,∑S:Finset Mark,
      r^S.card*(if Disjoint I J∧I∪J=S then F I*G J else 0):=by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.sum_comm]
    _≤∑I:Finset Mark,∑J:Finset Mark,(r^I.card*F I)*(r^J.card*G J):=by
      apply Finset.sum_le_sum
      intro I _
      apply Finset.sum_le_sum
      intro J _
      by_cases hd:Disjoint I J
      · simp_rw [hd,true_and,mul_ite,mul_zero]
        rw [Finset.sum_eq_single (I∪J)]
        · rw [if_pos rfl,actualExternalLabelWeight r I J hd];ring_nf
        · intro S _ hS
          rw [if_neg (Ne.symm hS)]
        · simp
      · simp [hd]
        positivity
    _=_:=by rw [Finset.sum_mul];simp_rw [Finset.mul_sum]

def actualOldPositivePartitionChoice432 :
    List (Finset Mark→ℝ)→Finset Mark→List (Finset Mark×Finset Mark)→ℝ
  | [],S,[]=>if S=∅ then 1 else 0
  | [],_,_::_=>0
  | _::_,_,[]=>0
  | F::rest,S,(I,J)::choices=>
    if Disjoint I J∧I∪J=S then
      F I*actualOldPositivePartitionChoice432 rest J choices else 0

/-- For each exact chosen inherited subset tree, apply the
true exterior product mass bound and the one original
external sign (absolute1). Every prior selected bank price
must bound its own actual prior coefficient BEFORE the
outer inherited sum. -/
theorem actualOldInheritedChoiceMass_le432(odd:Mark→Bool)
    (w:List (Finset Mark→OldInheritedExt432 N.val))
    (p:List (Finset Mark→ℝ))(hlen:p.length=w.length)
    (hp:∀i:Fin w.length,∀S:Finset Mark,
      actualExteriorL1 (w.get i S)≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ S)
    (S:Finset Mark)(choices:List (Finset Mark×Finset Mark)):
    actualExteriorL1 (actualOldChronologicalInheritedChoice432 odd w S choices)≤
      actualOldPositivePartitionChoice432 p S choices:=by
  classical
  induction w generalizing p S choices with
  | nil=>
    have hp0:p=[]:=List.length_eq_zero_iff.mp (by simpa using hlen)
    subst p
    cases choices with
    | nil=>
      have h1:actualExteriorL1 (1:OldInheritedExt432 N.val)=1:=by
        have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:OldInheritedExt432 N.val):=by
          simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
        rw [←he];simp [actualExteriorL1,actualOutputCoefficient]
      by_cases h:S=∅ <;> simp [actualOldChronologicalInheritedChoice432,
        actualOldPositivePartitionChoice432,h,h1,actualExteriorL1_zero']
    | cons q qs=>simp [actualOldChronologicalInheritedChoice432,
      actualOldPositivePartitionChoice432,actualExteriorL1_zero']
  | cons F rest ih=>
    cases p with
    | nil=>simp at hlen
    | cons q ps=>
      cases choices with
      | nil=>simp [actualOldChronologicalInheritedChoice432,actualOldPositivePartitionChoice432,
          actualExteriorL1_zero']
      | cons ij cs=>
        have hq:∀S,actualExteriorL1 (F S)≤q S:=by
          intro S;simpa using hp ⟨0,by simp⟩ S
        have hl:ps.length=rest.length:=by simpa using hlen
        have ht:∀i:Fin rest.length,∀S:Finset Mark,
            actualExteriorL1 (rest.get i S)≤ps.get ⟨i.val,hl.symm ▸ i.isLt⟩ S:=by
          intro i S;simpa using hp i.succ S
        simp only [actualOldChronologicalInheritedChoice432,actualOldPositivePartitionChoice432]
        split
        · rw [actualExteriorL1_smul',actualExternalProductSignNorm,one_mul]
          exact (actualExteriorL1_mul_le _ _).trans
            (mul_le_mul (hq ij.1) (ih ps hl ht ij.2 cs)
              (actualExteriorL1_nonneg _) ((actualExteriorL1_nonneg _).trans (hq ij.1)))
        · simp [actualExteriorL1_zero']

def actualOldPositivePartitionMass432 :
    List (Finset Mark→ℝ)→Finset Mark→ℝ
  | []=>fun S=>if S=∅ then 1 else 0
  | F::rest=>actualOldPositiveExternalProduct432 F (actualOldPositivePartitionMass432 rest)

theorem actualOldPositivePartitionMass_nonneg432(p:List (Finset Mark→ℝ))
    (hp:∀F∈p,∀S,0≤F S)(S:Finset Mark):
    0≤actualOldPositivePartitionMass432 p S:=by
  classical
  induction p generalizing S with
  | nil=>unfold actualOldPositivePartitionMass432;split <;> norm_num
  | cons F rest ih=>
    simp only [actualOldPositivePartitionMass432,actualOldPositiveExternalProduct432]
    apply Finset.sum_nonneg
    intro I _
    apply Finset.sum_nonneg
    intro J _
    split
    · exact mul_nonneg (hp F (by simp) I) (ih (fun G hG=>hp G (by simp [hG])) J)
    · norm_num

theorem actualOldPositivePartitionNormBound432(r:ℝ)(hr:0≤r)
    (p:List (Finset Mark→ℝ))(hp:∀F∈p,∀S,0≤F S):
    actualOldPositiveExternalNorm432 r (actualOldPositivePartitionMass432 p)≤
      (p.map (actualOldPositiveExternalNorm432 r)).prod:=by
  classical
  induction p with
  | nil=>
    simp only [actualOldPositivePartitionMass432,List.map_nil,List.prod_nil]
    unfold actualOldPositiveExternalNorm432
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro I _ hI;simp [hI]
    · simp
  | cons F rest ih=>
    have ht:∀G∈rest,∀S,0≤G S:=fun G hG=>hp G (by simp [hG])
    simp only [actualOldPositivePartitionMass432,List.map_cons,List.prod_cons]
    exact (actualOldPositiveExternalNorm_mul_le432 r hr F _ (hp F (by simp))
      (actualOldPositivePartitionMass_nonneg432 rest ht)).trans
      (mul_le_mul_of_nonneg_left (ih ht) (by
        unfold actualOldPositiveExternalNorm432
        exact Finset.sum_nonneg fun I _=>mul_nonneg (pow_nonneg hr _) (hp F (by simp) I)))

theorem actualOldPositivePartitionMass_choiceSum432(p:List (Finset Mark→ℝ))(S:Finset Mark):
    actualOldPositivePartitionMass432 p S=
      ((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) p.length).map
        (actualOldPositivePartitionChoice432 p S)).sum:=by
  classical
  induction p generalizing S with
  | nil=>simp [actualOldPositivePartitionMass432,
      actualOldChronologicalInheritedChoiceRoster432,actualOldPositivePartitionChoice432]
  | cons F rest ih=>
    simp only [actualOldPositivePartitionMass432,actualOldPositiveExternalProduct432,
      List.length_cons,actualOldChronologicalInheritedChoiceRoster432,
      List.map_flatMap,List.sum_flatten,List.map_map]
    rw [←Fintype.sum_prod_type,←Finset.sum_toList]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ij _
    rw [ih ij.2]
    by_cases h:Disjoint ij.1 ij.2∧ij.1∪ij.2=S
    · let cs:=actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) rest.length
      have hlin:F ij.1*((cs.map (actualOldPositivePartitionChoice432 rest ij.2)).sum)=
          (cs.map (fun c=>F ij.1*actualOldPositivePartitionChoice432 rest ij.2 c)).sum:=by
        induction cs with
        | nil=>simp
        | cons c cs hc=>simp [List.map_cons,List.sum_cons,mul_add,hc]
      simpa [actualOldPositivePartitionChoice432,h,cs] using hlin
    · simp [actualOldPositivePartitionChoice432,h]

/-- All true chosen external partitions, before their signed
sum, satisfy the product of genuine per-occurrence positive
prior prices. The external label count is charged by r once
on the disjoint union, not separately for every pair. -/
theorem actualOldInheritedAllPartitionMassBound432(odd:Mark→Bool)(r:ℝ)(hr:0≤r)
    (w:List (Finset Mark→OldInheritedExt432 N.val))
    (p:List (Finset Mark→ℝ))(hlen:p.length=w.length)
    (hp:∀i:Fin w.length,∀S:Finset Mark,
      actualExteriorL1 (w.get i S)≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ S)
    (hPos:∀F∈p,∀S,0≤F S):
    (∑S:Finset Mark,r^S.card*
      (((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) w.length).map
        (fun c=>actualExteriorL1 (actualOldChronologicalInheritedChoice432 odd w S c))).sum))≤
      (p.map (actualOldPositiveExternalNorm432 r)).prod:=by
  classical
  calc
    _≤ actualOldPositiveExternalNorm432 r (actualOldPositivePartitionMass432 p):=by
      unfold actualOldPositiveExternalNorm432
      apply Finset.sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      rw [actualOldPositivePartitionMass_choiceSum432,hlen]
      let cs:=actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) w.length
      change (cs.map (fun c=>actualExteriorL1
          (actualOldChronologicalInheritedChoice432 odd w S c))).sum≤
        (cs.map (actualOldPositivePartitionChoice432 p S)).sum
      induction cs with
      | nil=>simp
      | cons c cs hc=>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (actualOldInheritedChoiceMass_le432 odd w p hlen hp S c) hc
    _≤_:=actualOldPositivePartitionNormBound432 r hr p hPos

end
end Step17Source.Occupied.Marked
