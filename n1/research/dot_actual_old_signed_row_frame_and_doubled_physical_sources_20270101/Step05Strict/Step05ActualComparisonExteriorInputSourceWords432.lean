import Step05ActualThreeListExteriorBranchExpansion432

/-! Literal selected comparison source as the original exact numbered
whole-CAR branches, now directly in the true input exterior word
carrier of the exact three-list Wick evaluator. Full original chosen
region read sidecars remain separately attached; flattening values
never licenses deletion of their reads. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 OriginalActualThreeListArgumentMatrices948
variable {n:ℕ} {F:Type*}[DecidableEq F] {Owner Read:Type*}

def actualComparisonChoiceSourceWords432 (e:Fin n≃F)
    (t:ActualComparisonSelectedRegionChoice432 n Owner Read):
    List (ActualExteriorSourceWord432 (SignedSlot F)):=
  (completeComparisonBranches t.term.2).map fun b=>
    (t.term.1*b.coeff,b.signedSlots.map (actualComparisonSignedMode432 e))

def actualComparisonRegionSourceWords432 (e:Fin n≃F)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    List (ActualExteriorSourceWord432 (SignedSlot F)):=
  (actualComparisonSelectedRegionChoices432 rs).flatMap (actualComparisonChoiceSourceWords432 e)

theorem actualComparisonChoiceSourceWordValue432 (e:Fin n≃F)
    (a:ℂ)(b:ComparisonBranch n):
    actualExteriorSourceWordValue432
      (a*b.coeff,b.signedSlots.map (actualComparisonSignedMode432 e)) =
      a • actualComparisonModeBranchValue432 e b:=by
  simp [actualExteriorSourceWordValue432,actualWickSideExteriorWord432,
    actualComparisonModeBranchValue432,actualComparisonExteriorModeWord432,
    List.map_map,smul_smul]

theorem actualComparisonChoiceSourceWords432_exact (e:Fin n≃F)
    (t:ActualComparisonSelectedRegionChoice432 n Owner Read):
    ((actualComparisonChoiceSourceWords432 e t).map actualExteriorSourceWordValue432).sum =
      actualComparisonOccurrenceTermBranchSymbol432 e t.term:=by
  unfold actualComparisonChoiceSourceWords432 actualComparisonOccurrenceTermBranchSymbol432
  simp only [List.map_map,Function.comp_def,actualComparisonChoiceSourceWordValue432]
  generalize completeComparisonBranches t.term.2 = l
  induction l with
  | nil=>simp
  | cons b l ih=>simp [ih,smul_add]

theorem actualComparisonRegionSourceWords432_exact (e:Fin n≃F)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    ((actualComparisonRegionSourceWords432 e rs).map actualExteriorSourceWordValue432).sum =
      actualWholeComparisonSymbol ((rs.map fun r=>r.map ActualComparisonSelectedRegionTerm432.term).map
        fun r=>r.map (actualComparisonOccurrenceTermPhysical432 e)):=by
  unfold actualComparisonRegionSourceWords432
  rw [←actualComparisonSelectedRegionWholeSymbol432 e rs]
  generalize actualComparisonSelectedRegionChoices432 rs = choices
  induction choices with
  | nil=>rfl
  | cons t ts ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,
      actualComparisonChoiceSourceWords432_exact,Function.comp_def]

theorem actualComparisonRegionSourceWords432_distinct (e:Fin n≃F)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read)))
    (w:ActualExteriorSourceWord432 (SignedSlot F))
    (hw:w∈actualComparisonRegionSourceWords432 e rs):
    w.2.Nodup:=by
  rcases List.mem_flatMap.mp hw with ⟨t,ht,hw'⟩
  rcases List.mem_map.mp hw' with ⟨b,hb,rfl⟩
  exact (actualCompleteComparisonBranchDistinct432 t.term.2 b hb).map (actualComparisonSignedMode432_injective e)

def actualExteriorSourceWordPrice432 {σ:Type*}(v:ℝ)(w:ActualExteriorSourceWord432 σ):ℝ:=
  ‖w.1‖*v^w.2.length

theorem actualComparisonChoiceSourceWords432_price (e:Fin n≃F)(v:ℝ)
    (t:ActualComparisonSelectedRegionChoice432 n Owner Read):
    ((actualComparisonChoiceSourceWords432 e t).map (actualExteriorSourceWordPrice432 v)).sum =
      actualComparisonCompleteChoicePrice432 v t.term:=by
  unfold actualComparisonChoiceSourceWords432 actualComparisonCompleteChoicePrice432
  simp only [List.map_map,Function.comp_def,actualExteriorSourceWordPrice432,List.length_map,norm_mul,mul_assoc]
  exact List.sum_map_mul_left _ _ _

theorem actualComparisonRegionSourceWords432_price (e:Fin n≃F)(v:ℝ)(hv:0≤v)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    ((actualComparisonRegionSourceWords432 e rs).map (actualExteriorSourceWordPrice432 v)).sum ≤
      ((rs.map fun r=>r.map ActualComparisonSelectedRegionTerm432.term).map
        fun r=>(r.map (actualComparisonRawChoicePrice432 v)).sum).prod:=by
  apply le_trans _ (actualComparisonSelectedRegionWholePrice432 v hv rs)
  unfold actualComparisonRegionSourceWords432
  generalize actualComparisonSelectedRegionChoices432 rs = choices
  induction choices with
  | nil=>rfl
  | cons t ts ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      actualComparisonChoiceSourceWords432_price,Function.comp_def]
    exact add_le_add (le_refl _) ih

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComparisonRegionSourceWords432_exact
#print axioms Step17Source.Occupied.Marked.actualComparisonRegionSourceWords432_distinct
#print axioms Step17Source.Occupied.Marked.actualComparisonRegionSourceWords432_price
