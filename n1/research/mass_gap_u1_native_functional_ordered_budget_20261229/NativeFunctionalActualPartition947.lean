import XuGap.NativeFunctionalMixedBudget947
import Mathlib.Data.Finset.Union
namespace XuGap.NativeFunctionalMixedBudget947
noncomputable section
open scoped BigOperators

/-- Actual proper marked partition: the distinguished original
label ID belongs to exactly one disjoint block. Repeated physical
site labels are distinct IDs before this step. -/
theorem marked_owner_exists {L:Type*} [DecidableEq L]
    (P:Finset (Finset L)) (mark:L)
    (hm:mark∈P.biUnion id)
    (hdis:∀A∈P,∀B∈P,A≠B→Disjoint A B):
    ∃owner∈P,∀J∈P,(mark∈J ↔ J=owner) := by
  obtain ⟨owner,ho,hmO⟩:=Finset.mem_biUnion.mp hm
  refine ⟨owner,ho,?_⟩
  intro J hJ
  constructor
  · intro hmJ
    by_contra hne
    exact (Finset.disjoint_left.mp (hdis J hJ owner ho hne) hmJ hmO)
  · intro h
    subst J
    exact hmO

/-- Exactly one marked-owner factor in every actual partition,
including a vanished or zero-dimensional A source estimate. -/
theorem actual_partition_small_factor {L:Type*} [DecidableEq L]
    (P:Finset (Finset L)) (mark:L) (δ:ℝ) (f:Finset L→ℝ)
    (hm:mark∈P.biUnion id)
    (hdis:∀A∈P,∀B∈P,A≠B→Disjoint A B):
    (∏ J∈P,(if mark∈J then δ*f J else f J))=
      δ*(∏ J∈P,f J):=by
  obtain ⟨owner,ho,howner⟩:=marked_owner_exists P mark hm hdis
  calc
    _=∏ J∈P,(if J=owner then δ*f J else f J):=by
      apply Finset.prod_congr rfl
      intro J hJ
      by_cases h:J=owner
      · rw [if_pos ((howner J hJ).2 h),if_pos h]
      · rw [if_neg (fun hm=>h ((howner J hJ).1 hm)),if_neg h]
    _=_:=unique_owner_product P owner ho δ f

end
end XuGap.NativeFunctionalMixedBudget947
#print axioms XuGap.NativeFunctionalMixedBudget947.marked_owner_exists
#print axioms XuGap.NativeFunctionalMixedBudget947.actual_partition_small_factor

