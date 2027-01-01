import ActualPaperMarkedRootLegalPacking432
import ActualPaperMarkedMissingRareHit432

/-! The marked source's mandatory *original-current-flag* owner is
a literal selected exceptional vertex. Bound a finite admissible
collection of nonempty owner selections by the same nonnegative
weighted hit roster. Neither independence of the interacting law nor
a numerical bound on that roster is hidden in the statement. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X V:Type*}[DecidableEq X][DecidableEq V]
noncomputable section

theorem actualPaperLegalPackingComponentHasExceptional432
    (P:ActualPaperMarkedLegalPacking432 X V)(root:V)(hr:root∈P.vertices):
    ((actualPaperMarkedComponent432 P.vertices P.enlargedSupport root)∩P.exceptional).Nonempty:=by
  classical
  let C:=actualPaperMarkedComponent432 P.vertices P.enlargedSupport root
  obtain ⟨x,hx⟩:=actualPaperLegalPackingComponentNonemptyFlags432 P root hr
  obtain ⟨v,hv,hxv⟩:=Finset.mem_biUnion.mp hx
  have hb:v∈P.vertices:=by
    have h: C⊆P.vertices:=by
      unfold C actualPaperMarkedComponent432
      exact Finset.filter_subset _ _
    exact h hv
  have he:v∈P.exceptional:=by
    by_contra hn
    rw [P.regular_empty v hb hn] at hxv
    exact Finset.notMem_empty x hxv
  exact ⟨v,Finset.mem_inter.mpr ⟨hv,he⟩⟩

theorem actualPaperAdmissibleMandatoryOwnerPrice432
    (hits:Finset V)(admissible:Finset (Finset V))(w:V→ℝ)
    (value:Finset V→ℝ)(m A B:ℝ)
    (hm:0≤m)(hA:0≤A)(hB:0≤B)
    (hw:∀v∈hits,0≤w v)
    (hadmissible:admissible⊆hits.powerset.erase ∅)
    (hvalue:∀T∈admissible,|value T|≤∏ v∈T,w v)
    (hbudget:∑v∈hits,w v≤A*m*B)(hspare:A*B≤1/8):
    ∑T∈admissible,|value T|≤A*m*B*Real.exp (m/8):=by
  classical
  calc
    _≤∑T∈admissible,∏v∈T,w v:=Finset.sum_le_sum hvalue
    _≤∑T∈hits.powerset.erase ∅,∏v∈T,w v:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg hadmissible
      intro T hT _
      have hsub:T⊆hits:=Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
      exact Finset.prod_nonneg (fun v hv=>hw v (hsub hv))
    _≤_:=actualPaperMandatoryRareSubsetCover432 hits w m A B hm hA hB hw hbudget hspare

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperLegalPackingComponentHasExceptional432
#print axioms Step17Source.Occupied.Marked.actualPaperAdmissibleMandatoryOwnerPrice432
