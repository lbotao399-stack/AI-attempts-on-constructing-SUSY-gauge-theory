import Step05ActualConcretePhysicalThreeListBranchRead432

/-! Actual concrete source positive price before the original
valid physical path assignments. One input radius per surviving
signed source slot, one original scalar product. No output cardinal
multiplicity or second contact h factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {f:Type}[Fintype f][LinearOrder f][LinearOrder (SignedSlot f)]
variable {n:ℕ}{Owner Read:Type*}

abbrev ActualThreeListConcreteWord432 (f:Type):=
  ActualExteriorSourceWord432 f × ActualExteriorSourceWord432 (SignedSlot f) ×
    ActualExteriorSourceWord432 (SignedSlot f)

def actualConcreteThreeListSourceBranchPrice432 (v:ℝ)
    (w:ActualThreeListConcreteWord432 f):ℝ:=
  ‖w.1.1*w.2.1.1*w.2.2.1‖ * v^(threeListKey w.1.2 w.2.1.2 w.2.2.2).length

theorem actualConcreteThreeListSourceBranchPrice432_factor (v:ℝ)
    (a:ActualExteriorSourceWord432 f)(b q:ActualExteriorSourceWord432 (SignedSlot f)):
    actualConcreteThreeListSourceBranchPrice432 v (a,b,q)=
      actualExteriorSourceWordPrice432 v a*actualExteriorSourceWordPrice432 v b*
        actualExteriorSourceWordPrice432 v q:=by
  simp [actualConcreteThreeListSourceBranchPrice432,actualExteriorSourceWordPrice432,
    threeListKey_length432,pow_add]
  ring

private theorem actualConcreteSourcePriceFlatMap432 {α β:Type}
    (a:List α)(b:List β)(p:α→ℝ)(q:β→ℝ):
    ((a.flatMap fun x=>b.map fun y=>p x*q y)).sum=(a.map p).sum*(b.map q).sum:=by
  induction a with
  | nil=>simp
  | cons x a ih=>
    simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,add_mul,ih]
    rw [List.sum_map_mul_left]

theorem actualConcreteThreeListSourceListPrice432 (v:ℝ)
    (raw:List (ActualExteriorSourceWord432 f))
    (old comp:List (ActualExteriorSourceWord432 (SignedSlot f))):
    ((raw.flatMap fun a=>old.flatMap fun b=>comp.map fun q=>(a,b,q)).map
      (actualConcreteThreeListSourceBranchPrice432 v)).sum=
      (raw.map (actualExteriorSourceWordPrice432 v)).sum*
      (old.map (actualExteriorSourceWordPrice432 v)).sum*
      (comp.map (actualExteriorSourceWordPrice432 v)).sum:=by
  have hprice:∀ a:ActualExteriorSourceWord432 f,
      ((old.flatMap fun b=>comp.map fun q=>(a,b,q)).map
        (actualConcreteThreeListSourceBranchPrice432 v)).sum=
        actualExteriorSourceWordPrice432 v a *
          ((old.map (actualExteriorSourceWordPrice432 v)).sum*
            (comp.map (actualExteriorSourceWordPrice432 v)).sum):=by
    intro a
    simp only [List.map_flatMap,List.map_map,Function.comp_def,
      actualConcreteThreeListSourceBranchPrice432_factor]
    have h:=actualConcreteSourcePriceFlatMap432 old comp
      (fun b=>actualExteriorSourceWordPrice432 v a*actualExteriorSourceWordPrice432 v b)
      (actualExteriorSourceWordPrice432 v)
    rw [h,List.sum_map_mul_left,mul_assoc]
  induction raw with
  | nil=>simp
  | cons a raw ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,hprice,ih,
      List.map_cons,List.sum_cons,add_mul,mul_assoc]

theorem actualConcreteThreeListSourcePrice432 (v:ℝ)(hv:0≤v)
    (e:Fin n≃f)(raw:ExteriorAlgebra ℂ (f→₀ℂ))
    (old:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ))
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    ((actualThreeListConcreteSourceBranchWords432 e raw old rs).map
      (actualConcreteThreeListSourceBranchPrice432 v)).sum ≤
      actualCanonicalExteriorRadius432 v raw * actualCanonicalExteriorRadius432 v old *
        ((rs.map fun r=>r.map ActualComparisonSelectedRegionTerm432.term).map
          fun r=>(r.map (actualComparisonRawChoicePrice432 v)).sum).prod:=by
  unfold actualThreeListConcreteSourceBranchWords432
  rw [actualConcreteThreeListSourceListPrice432,actualCanonicalExteriorSourceWords432_price,
    actualCanonicalExteriorSourceWords432_price]
  apply mul_le_mul_of_nonneg_left (actualComparisonRegionSourceWords432_price e v hv rs)
  unfold actualCanonicalExteriorRadius432
  positivity

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualConcreteThreeListSourcePrice432
