import ActualOldOccupiedInheritedVariantPointPrice432
import ActualOldSelectedComponentInheritedRoleOrder432

/-! Literal original per-numbered E variant roster. Enumerate
only actual selected exponent copy keys, NOT every copy in an
unselected prior universe or once per unrelated component.
Each original base count's factorial stays unchanged.
Variant selection precedes actual decorated graph construction;
this algebra does not infer equality of different graphs.
Source-only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators
variable {E:Type}{mult:E→ℕ}
local notation "Copy"=>Σe:E,Fin(mult e)

def actualOldOccupiedEAllowedVariants432(remote:Bool):List ActualOldOccupiedEVariant432:=
  if remote then [.principal,.companion] else [.raw]

theorem actualOldOccupiedEAllowedVariantsMem432(remote:Bool)(v:ActualOldOccupiedEVariant432):
    v∈actualOldOccupiedEAllowedVariants432 remote↔
      actualOldOccupiedEVariantValid432 remote v:=by
  cases remote <;> cases v <;> simp [actualOldOccupiedEAllowedVariants432,actualOldOccupiedEVariantValid432]

theorem actualOldOccupiedEAllowedVariantsNodup432(remote:Bool):
    (actualOldOccupiedEAllowedVariants432 remote).Nodup:=by
  cases remote <;> simp [actualOldOccupiedEAllowedVariants432]

def actualOldOccupiedEVariantRoles432(remote:Copy→Bool):
    List Copy→List (List (Copy×ActualOldOccupiedEVariant432))
  | []=>[[]]
  | c::cs=>(actualOldOccupiedEAllowedVariants432 (remote c)).flatMap
    (fun v=>(actualOldOccupiedEVariantRoles432 remote cs).map (List.cons (c,v)))

theorem actualOldOccupiedEVariantRolesCopyShape432(remote:Copy→Bool)
    (cs:List Copy)(vs:List (Copy×ActualOldOccupiedEVariant432))
    (h:vs∈actualOldOccupiedEVariantRoles432 remote cs):
    vs.map Prod.fst=cs:=by
  induction cs generalizing vs with
  | nil=>simp [actualOldOccupiedEVariantRoles432] at h;subst vs;rfl
  | cons c cs ih=>
    simp only [actualOldOccupiedEVariantRoles432,List.mem_flatMap,List.mem_map] at h
    obtain ⟨v,hv,us,hu,rfl⟩:=h
    simp [ih us hu]

theorem actualOldOccupiedEVariantRolesValid432(remote:Copy→Bool)
    (cs:List Copy)(vs:List (Copy×ActualOldOccupiedEVariant432))
    (h:vs∈actualOldOccupiedEVariantRoles432 remote cs):
    ∀r∈vs,actualOldOccupiedEVariantValid432 (remote r.1) r.2:=by
  induction cs generalizing vs with
  | nil=>simp [actualOldOccupiedEVariantRoles432] at h;subst vs;simp
  | cons c cs ih=>
    simp only [actualOldOccupiedEVariantRoles432,List.mem_flatMap,List.mem_map] at h
    obtain ⟨v,hv,us,hu,rfl⟩:=h
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (actualOldOccupiedEAllowedVariantsMem432 _ _).mp hv
    · exact ih us hu r hr

theorem actualOldOccupiedEAllowedScalarSum432(remote:Bool)(good:Bool)(hard int:ℝ):
    ((actualOldOccupiedEAllowedVariants432 remote).map
      (fun v=>actualOldOccupiedEVariantScalar432 v good hard int)).sum=
      actualOldOccupiedERawScalar432 good hard:=by
  cases remote <;> simp [actualOldOccupiedEAllowedVariants432,actualOldOccupiedEVariantScalar432]

/-- Full original finite scalar factor restoration before
the decorated component graph is formed. No extra factorial,
one common original list and its actual variant roster. -/
theorem actualOldOccupiedEVariantRolesScalarSum432(remote:Copy→Bool)
    (good:Copy→Bool)(hard int:Copy→ℝ)(cs:List Copy):
    ((actualOldOccupiedEVariantRoles432 remote cs).map
      (fun vs=>(vs.map (fun cv=>actualOldOccupiedEVariantScalar432 cv.2
        (good cv.1) (hard cv.1) (int cv.1))).prod)).sum=
      (cs.map (fun c=>actualOldOccupiedERawScalar432 (good c) (hard c))).prod:=by
  induction cs with
  | nil=>simp [actualOldOccupiedEVariantRoles432]
  | cons c cs ih=>
    simp only [actualOldOccupiedEVariantRoles432,List.map_flatMap,List.sum_flatten,
      List.map_map,List.map_cons,List.prod_cons]
    have hlin(v:ActualOldOccupiedEVariant432):
        ((actualOldOccupiedEVariantRoles432 remote cs).map
          (fun vs=>actualOldOccupiedEVariantScalar432 v (good c) (hard c) (int c)*
            (vs.map (fun cv=>actualOldOccupiedEVariantScalar432 cv.2
              (good cv.1) (hard cv.1) (int cv.1))).prod)).sum=
          actualOldOccupiedEVariantScalar432 v (good c) (hard c) (int c)*
            (cs.map (fun c=>actualOldOccupiedERawScalar432 (good c) (hard c))).prod:=by
      rw [List.sum_map_mul_left,ih]
    simp_rw [hlin,List.sum_map_mul_right,actualOldOccupiedEAllowedScalarSum432]

end
end Step17Source.Occupied.Marked