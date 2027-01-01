import ActualOldRatioSelectedPhysicalBlockSubsetEquiv432

/-! Numerical scalar product under the EXACT original finite
selection subset equivalence. Distinct physical block fibers
are disjoint as LABELS, not as physical coordinate supports.
This is only algebra before the original one-Used/outer
integral and actual nonratio observer read binding. Source only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Label Block:Type}[DecidableEq Label][DecidableEq Block]
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
variable (u:ActualOldRatioAllSelectedBlockChoices432 S q H)(v:Label→ℂ)

theorem actualOldRatioSelectedBlockChoicesDisjoint432(b b':H)(hne:b≠b'):
    Disjoint (u b).val (u b').val:=by
  rw [Finset.disjoint_left]
  intro l hl hl'
  have he:=(Finset.mem_filter.mp ((u b).property.1 hl)).2
  have he':=(Finset.mem_filter.mp ((u b').property.1 hl')).2
  exact hne (Subtype.ext (he.symm.trans he'))

theorem actualOldRatioSelectedBlockUnionProduct432:
    (∏l∈(actualOldRatioSelectedBlockUnion432 S q H u).val,v l)=
      ∏b:H,∏l∈(u b).val,v l:=by
  classical
  change (∏l∈Finset.univ.biUnion (fun b:H=>(u b).val),v l)=_
  rw [Finset.prod_biUnion]
  intro b _ b' _ hne
  exact actualOldRatioSelectedBlockChoicesDisjoint432 S q H u b b' hne

theorem actualOldRatioOriginalSelectedBlockProduct432(t:ActualOldRatioSelectedImage432 S q H):
    (∏l∈t.val,v l)=∏b:H,∏l∈
      (actualOldRatioSelectedBlockRestriction432 S q H t b).val,v l:=by
  have he:actualOldRatioSelectedBlockUnion432 S q H (actualOldRatioSelectedBlockRestriction432 S q H t)=t:=
    (actualOldRatioSelectedBlockSubsetEquiv432 S q H).symm_apply_apply t
  calc
    _=(∏l∈(actualOldRatioSelectedBlockUnion432 S q H
      (actualOldRatioSelectedBlockRestriction432 S q H t)).val,v l):=
      congrArg (fun u:ActualOldRatioSelectedImage432 S q H=>∏l∈u.val,v l) he.symm
    _=_:=actualOldRatioSelectedBlockUnionProduct432 S q H _ v

end
end Step17Source.Occupied.Marked
