import Step05ActualThreeListConcreteSourceExpansion432

/-! Keep the literal selected region choice on every first three-list input
branch. The original region ownership and deleted-letter reads remain
available before the assignment graph is built. Forgetting this sidecar is
exactly the independently proved numerical branch list, with multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
variable {f:Type}[Fintype f][LinearOrder f][LinearOrder (SignedSlot f)]
variable {n:ℕ}{Owner Read:Type*}

structure ActualConcreteComparisonBranch432 (f:Type)(n:ℕ)(Owner Read:Type*) where
  choice : ActualComparisonSelectedRegionChoice432 n Owner Read
  word : ActualExteriorSourceWord432 (SignedSlot f)

def actualConcreteComparisonBranches432 (e:Fin n≃f)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    List (ActualConcreteComparisonBranch432 f n Owner Read):=
  (actualComparisonSelectedRegionChoices432 rs).flatMap fun t=>
    (actualComparisonChoiceSourceWords432 e t).map fun w=>⟨t,w⟩

theorem actualConcreteComparisonBranches_forget432 (e:Fin n≃f)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    (actualConcreteComparisonBranches432 e rs).map ActualConcreteComparisonBranch432.word=
      actualComparisonRegionSourceWords432 e rs:=by
  unfold actualConcreteComparisonBranches432 actualComparisonRegionSourceWords432
  simp [List.map_flatMap,List.map_map,Function.comp_def]

theorem actualConcreteComparisonBranches_choice432 (e:Fin n≃f)
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read)))
    (b:ActualConcreteComparisonBranch432 f n Owner Read)
    (hb:b∈actualConcreteComparisonBranches432 e rs):
    b.choice∈actualComparisonSelectedRegionChoices432 rs ∧
      b.word∈actualComparisonChoiceSourceWords432 e b.choice:=by
  rcases List.mem_flatMap.mp hb with ⟨t,ht,hb'⟩
  rcases List.mem_map.mp hb' with ⟨w,hw,rfl⟩
  exact ⟨ht,hw⟩

def actualConcreteThreeListComparisonProvenance432 (e:Fin n≃f)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ))
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):=
  (actualCanonicalExteriorSourceWords432 raw).flatMap fun a=>
    (actualCanonicalExteriorSourceWords432 old).flatMap fun b=>
      (actualConcreteComparisonBranches432 e rs).map fun q=>(a,b,q)

theorem actualConcreteThreeListComparisonProvenance_forget432 (e:Fin n≃f)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ))
    (rs:List (List (ActualComparisonSelectedRegionTerm432 n Owner Read))):
    (actualConcreteThreeListComparisonProvenance432 e raw old rs).map
      (fun q=>(q.1,q.2.1,q.2.2.word))=
      actualThreeListConcreteSourceBranchWords432 e raw old rs:=by
  unfold actualConcreteThreeListComparisonProvenance432 actualThreeListConcreteSourceBranchWords432
  rw [List.map_flatMap]
  apply congrArg (fun g=>(actualCanonicalExteriorSourceWords432 raw).flatMap g)
  funext a
  rw [List.map_flatMap]
  apply congrArg (fun g=>(actualCanonicalExteriorSourceWords432 old).flatMap g)
  funext b
  rw [←actualConcreteComparisonBranches_forget432 e rs,List.map_map,List.map_map]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualConcreteComparisonBranches_forget432
#print axioms Step17Source.Occupied.Marked.actualConcreteComparisonBranches_choice432
#print axioms Step17Source.Occupied.Marked.actualConcreteThreeListComparisonProvenance_forget432
