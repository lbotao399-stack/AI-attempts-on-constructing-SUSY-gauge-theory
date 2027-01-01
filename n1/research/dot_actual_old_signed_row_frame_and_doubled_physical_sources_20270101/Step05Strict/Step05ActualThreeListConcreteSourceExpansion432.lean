import Step05ActualCanonicalExteriorInputSourceWords432

/-! Concrete exact source replacement: original complete raw and old
exterior polynomials use their actual canonical physical basis words,
while comparison uses exact whole selected regional CAR branches with
original multiplicity. All branch keys are distinct. This is a direct
source evaluator; not an asserted identity to an unavailable wrapper. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
variable {f:Type}[Fintype f][LinearOrder f][LinearOrder (SignedSlot f)]
variable {n:ℕ} {Owner Read:Type*}
variable (e:Fin n≃f)
variable (raw:ExteriorAlgebra ℂ (f→₀ℂ))
variable (old:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ))
variable (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read)))

def actualThreeListConcreteSourceBranchWords432 :=
  (actualCanonicalExteriorSourceWords432 raw).flatMap fun a=>
    (actualCanonicalExteriorSourceWords432 old).flatMap fun b=>
      (actualComparisonRegionSourceWords432 e rs).map fun q=>(a,b,q)

theorem actualThreeListConcreteSourceBranchDistinct432
    (a:ActualExteriorSourceWord432 f)
    (b q:ActualExteriorSourceWord432 (SignedSlot f))
    (habq:(a,b,q)∈actualThreeListConcreteSourceBranchWords432 e raw old rs):
    a.2.Nodup ∧ b.2.Nodup ∧ q.2.Nodup:=by
  rcases List.mem_flatMap.mp habq with ⟨a',ha,hh⟩
  rcases List.mem_flatMap.mp hh with ⟨b',hb,hh'⟩
  rcases List.mem_map.mp hh' with ⟨q',hq,he⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩:=he
  exact ⟨actualCanonicalExteriorSourceWords432_distinct raw _ ha,
    actualCanonicalExteriorSourceWords432_distinct old _ hb,
    actualComparisonRegionSourceWords432_distinct e rs _ hq⟩

def actualThreeListConcreteSourceKey432
    (a:ActualExteriorSourceWord432 f)
    (b q:ActualExteriorSourceWord432 (SignedSlot f))
    (habq:(a,b,q)∈actualThreeListConcreteSourceBranchWords432 e raw old rs):
    Fin (threeListKey a.2 b.2 q.2).length ↪ ActualSlots f:=
  let h:=actualThreeListConcreteSourceBranchDistinct432 e raw old rs a b q habq
  actualThreeListKeyEmbedding432 a.2 b.2 q.2 h.1 h.2.1 h.2.2

def actualThreeListConcreteSourceBranchValue432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (w:ActualExteriorSourceWord432 f×ActualExteriorSourceWord432 (SignedSlot f)×
      ActualExteriorSourceWord432 (SignedSlot f)):
    ExteriorAlgebra ℂ (ActualSlots f→₀ℂ):=
  (w.1.1*w.2.1.1*w.2.2.1) • actualThreeListFormalWick432 c h
    (threeListKey w.1.2 w.2.1.2 w.2.2.2)

theorem actualThreeListConcreteSourceExpansion432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ):
    actualThreeListExteriorInputWick432 c h raw old
      (actualWholeComparisonSymbol ((rs.map fun r=>r.map ActualComparisonSelectedRegionTerm432.term).map
        fun r=>r.map (actualComparisonOccurrenceTermPhysical432 e))) =
      ((actualThreeListConcreteSourceBranchWords432 e raw old rs).map
        (actualThreeListConcreteSourceBranchValue432 c h)).sum:=by
  conv_lhs =>
    rw [←actualCanonicalExteriorSourceWords432_exact raw,
      ←actualCanonicalExteriorSourceWords432_exact old,
      ←actualComparisonRegionSourceWords432_exact e rs]
  erw [actualThreeListExteriorInputWickBranchExpansion432]
  unfold actualThreeListConcreteSourceBranchWords432
  generalize actualCanonicalExteriorSourceWords432 raw = ra
  generalize actualCanonicalExteriorSourceWords432 old = ol
  generalize actualComparisonRegionSourceWords432 e rs = co
  induction ra with
  | nil=>rfl
  | cons a ra ih=>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,←ih]
    congr 1
    clear ih
    induction ol with
    | nil=>rfl
    | cons b ol ihol=>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      congr 1
      · simp [List.map_map,Function.comp_def,actualThreeListConcreteSourceBranchValue432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualThreeListConcreteSourceKey432
#print axioms Step17Source.Occupied.Marked.actualThreeListConcreteSourceExpansion432
