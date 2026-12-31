import ActualOldInheritedChosenBasisEnvelope432
import ActualOldLaterAssignmentGuardedDirectRead432

/-! Exact chosen OLD canonical-basis convolution provenance.
If original decorated E eligibility depends on which actual
old occurrence supplies an open/sent slot, the coefficient of
the already-aggregated A cannot stand for those choices.
Retain each actual basis split before that aggregation.
Collision or invalid external masks zero. Positive sum is
the existing common chosen-basis envelope exactly. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

/-- One actual basis convolution choice at each original
occurrence, with cumulative remaining basis C. Original
canonical exterior product coefficient supplies its exact
collision zero and Koszul sign, not a guessed permutation. -/
def actualOldInheritedChosenProvenance432(odd:Mark→Bool):
    List (Finset Mark→Ext)→Finset Mark→List (Finset Mark×Finset Mark)→
      Basis→List (Basis×Basis)→ℂ
  | [],S,[],A,[]=>if S=∅∧A=∅ then 1 else 0
  | F::rest,S,(I,J)::cs,A,(B,C)::bs=>
    if Disjoint I J ∧ I∪J=S then
      actualExternalProductSign odd I J * actualOutputCoefficient B (F I)*
        actualOldInheritedChosenProvenance432 odd rest J cs C bs*
        actualOutputCoefficient A (actualOutputBasis B*actualOutputBasis C)
    else 0
  | _,_,_,_,_=>0

def actualOldInheritedProvenanceRoster432:ℕ→List (List (Basis×Basis))
  | 0=>[[]]
  | n+1=>(Finset.univ:Finset (Basis×Basis)).toList.flatMap
    (fun bc=>(actualOldInheritedProvenanceRoster432 n).map (List.cons bc))

/-- Exact finite signed read recovers the former aggregated
coefficient. Use this identity only before all actual physical
decorations that distinguish a provenance. -/
theorem actualOldInheritedChosenProvenanceSum432(odd:Mark→Bool)
    (w:List (Finset Mark→Ext))(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis):
    ((actualOldInheritedProvenanceRoster432 (N:=N) w.length).map
      (actualOldInheritedChosenProvenance432 odd w S cs A)).sum=
      actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd w S cs):=by
  classical
  induction w generalizing S cs A with
  | nil=>
    have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:Ext):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
    cases cs <;> by_cases h:S=∅ <;>
      simp [actualOldInheritedProvenanceRoster432,actualOldInheritedChosenProvenance432,
        actualOldChronologicalInheritedChoice432,h,←he,actualOutputCoefficient]
  | cons F rest ih=>
    cases cs with
    | nil=>
      simp [actualOldInheritedProvenanceRoster432,actualOldInheritedChosenProvenance432,
        actualOldChronologicalInheritedChoice432]
    | cons ij cs=>
      by_cases he:Disjoint ij.1 ij.2∧ij.1∪ij.2=S
      · simp only [actualOldInheritedProvenanceRoster432,List.length_cons,List.map_flatMap,
          List.sum_flatten,List.map_map,Function.comp_apply,actualOldInheritedChosenProvenance432,
          actualOldChronologicalInheritedChoice432,if_pos he,map_smul,smul_eq_mul,
          actualExteriorProductCoefficient]
        have hlin(bc:Basis×Basis):
          ((actualOldInheritedProvenanceRoster432 (N:=N) rest.length).map
            (fun bs=>actualExternalProductSign odd ij.1 ij.2*
              actualOutputCoefficient bc.1 (F ij.1)*
              actualOldInheritedChosenProvenance432 odd rest ij.2 cs bc.2 bs*
              actualOutputCoefficient A (actualOutputBasis bc.1*actualOutputBasis bc.2))).sum=
          actualExternalProductSign odd ij.1 ij.2*actualOutputCoefficient bc.1 (F ij.1)*
            actualOutputCoefficient bc.2 (actualOldChronologicalInheritedChoice432 odd rest ij.2 cs)*
            actualOutputCoefficient A (actualOutputBasis bc.1*actualOutputBasis bc.2):=by
          rw [List.sum_map_mul_right,List.sum_map_mul_left,ih]
        simp_rw [hlin,←Finset.sum_toList,Fintype.sum_prod_type,Finset.mul_sum]
        ring
      · simp [actualOldInheritedProvenanceRoster432,actualOldInheritedChosenProvenance432,
          actualOldChronologicalInheritedChoice432,he]

def actualOldInheritedChosenProvenancePrice432:
    List (Finset Mark→Basis→ℝ)→Finset Mark→List (Finset Mark×Finset Mark)→
      Basis→List (Basis×Basis)→ℝ
  | [],S,[],A,[]=>if S=∅∧A=∅ then 1 else 0
  | F::rest,S,(I,J)::cs,A,(B,C)::bs=>
    if Disjoint I J∧I∪J=S then F I B*
      actualOldInheritedChosenProvenancePrice432 rest J cs C bs*
      ‖actualOutputCoefficient A (actualOutputBasis B*actualOutputBasis C)‖
    else 0
  | _,_,_,_,_=>0

/-- Exact positive partition of the existing common
per-basis envelope. No new multiplicity or factor of
number of slots/roles merely by exposing provenance. -/
theorem actualOldInheritedChosenProvenancePriceSum432
    (p:List (Finset Mark→Basis→ℝ))(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis):
    ((actualOldInheritedProvenanceRoster432 (N:=N) p.length).map
      (actualOldInheritedChosenProvenancePrice432 p S cs A)).sum=
      actualOldInheritedChosenBasisPrice432 p S cs A:=by
  classical
  induction p generalizing S cs A with
  | nil=>cases cs <;> simp [actualOldInheritedProvenanceRoster432,
      actualOldInheritedChosenProvenancePrice432,actualOldInheritedChosenBasisPrice432]
  | cons F rest ih=>
    cases cs with
    | nil=>simp [actualOldInheritedProvenanceRoster432,actualOldInheritedChosenProvenancePrice432,
        actualOldInheritedChosenBasisPrice432]
    | cons ij cs=>
      by_cases he:Disjoint ij.1 ij.2∧ij.1∪ij.2=S
      · simp only [actualOldInheritedProvenanceRoster432,List.length_cons,List.map_flatMap,
          List.sum_flatten,List.map_map,Function.comp_apply,actualOldInheritedChosenProvenancePrice432,
          actualOldInheritedChosenBasisPrice432,if_pos he,actualOldPositiveExteriorBasisProduct432]
        simp_rw [List.sum_map_mul_right,List.sum_map_mul_left,ih,←Finset.sum_toList,Fintype.sum_prod_type]
      · simp [actualOldInheritedProvenanceRoster432,actualOldInheritedChosenProvenancePrice432,
          actualOldInheritedChosenBasisPrice432,he]

/-- A noncolliding canonical provenance retains the empty
basis positions too. The first bases form a disjoint
partition of the chosen A, without dropping physical roles. -/
def actualOldValidBasisProvenance432 :
    Basis→List (Basis×Basis)→Prop
  | A,[]=>A=∅
  | A,(B,C)::bs=>Disjoint B C∧B∪C=A∧actualOldValidBasisProvenance432 C bs

theorem actualOldValidBasisProvenance_union432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs):
    (bs.map Prod.fst).foldr (·∪·) ∅=A:=by
  induction bs generalizing A with
  | nil=>simpa [actualOldValidBasisProvenance432] using hv.symm
  | cons bc bs ih=>
    rcases hv with ⟨hd,hu,ht⟩
    simpa [List.map_cons,ih bc.2 ht] using hu

private theorem actualOldProvenanceMemberSubset432 (l:List Basis)(B:Basis)(hb:B∈l):
    B⊆l.foldr (·∪·) ∅:=by
  induction l with
  | nil=>simp at hb
  | cons C cs ih=>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Finset.subset_union_left
    · exact (ih hb).trans Finset.subset_union_right

theorem actualOldValidBasisProvenance_disjoint432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs):
    (bs.map Prod.fst).Pairwise Disjoint:=by
  induction bs generalizing A with
  | nil=>simp
  | cons bc bs ih=>
    rcases hv with ⟨hd,hu,ht⟩
    simp only [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih bc.2 ht⟩
    intro B hB
    apply Disjoint.mono_right _ hd
    rw [←actualOldValidBasisProvenance_union432 bc.2 bs ht]
    exact actualOldProvenanceMemberSubset432 _ _ hB

theorem actualOldInheritedChosenProvenancePrice_nonneg432
    (p:List (Finset Mark→Basis→ℝ))(hp:∀F∈p,∀I B,0≤F I B)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (A:Basis)(bs:List (Basis×Basis)):
    0≤actualOldInheritedChosenProvenancePrice432 p S cs A bs:=by
  induction p generalizing S cs A bs with
  | nil=>cases cs <;> cases bs <;> simp [actualOldInheritedChosenProvenancePrice432] <;> positivity
  | cons F rest ih=>
    cases cs <;> cases bs <;> simp only [actualOldInheritedChosenProvenancePrice432]
    rename_i ij cs bc bs
    split
    · exact mul_nonneg (mul_nonneg (hp F (by simp) ij.1 bc.1)
        (ih (fun G hG=>hp G (by simp [hG])) ij.2 cs bc.2 bs)) (norm_nonneg _)
    · exact le_rfl

theorem actualOldInheritedChosenProvenancePrice_bound432 (odd:Mark→Bool)
    (w:List (Finset Mark→Ext))(p:List (Finset Mark→Basis→ℝ))
    (hlen:p.length=w.length)
    (hp:∀i:Fin w.length,∀I B,
      ‖actualOutputCoefficient B (w.get i I)‖≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ I B)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis)):
    ‖actualOldInheritedChosenProvenance432 odd w S cs A bs‖≤
      actualOldInheritedChosenProvenancePrice432 p S cs A bs:=by
  induction w generalizing p S cs A bs with
  | nil=>
    have he:p=[]:=List.length_eq_zero_iff.mp (by simpa using hlen)
    subst p
    cases cs <;> cases bs <;>
      simp [actualOldInheritedChosenProvenance432,actualOldInheritedChosenProvenancePrice432]
  | cons F rest ih=>
    cases p with
    | nil=>simp at hlen
    | cons q ps=>
      cases cs <;> cases bs <;> simp only [actualOldInheritedChosenProvenance432,
        actualOldInheritedChosenProvenancePrice432,norm_zero,le_refl]
      rename_i ij cs bc bs
      have hq:∀I B,‖actualOutputCoefficient B (F I)‖≤q I B:=by
        intro I B;simpa using hp ⟨0,by simp⟩ I B
      have hl:ps.length=rest.length:=by simpa using hlen
      have ht:∀i:Fin rest.length,∀I B,‖actualOutputCoefficient B (rest.get i I)‖≤
          ps.get ⟨i.val,hl.symm ▸ i.isLt⟩ I B:=by
        intro i I B;simpa using hp i.succ I B
      split
      · simp only [norm_mul,actualExternalProductSignNorm,one_mul]
        have hh:=ih ps hl ht ij.2 cs bc.2 bs
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hq ij.1 bc.1) hh (norm_nonneg _)
            ((norm_nonneg _).trans (hq ij.1 bc.1))) (norm_nonneg _)
      · simp

end
end Step17Source.Occupied.Marked