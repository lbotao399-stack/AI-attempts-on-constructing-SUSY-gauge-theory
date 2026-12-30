import Endpoint.Difference
import ExteriorRead.Cells

/-! Anchored joint readings are sums of partial readings, with the other positions uncut. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {ι : Type} [DecidableEq ι]
variable {β E : Type} [Fintype ι] [Fintype β]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Y : (ι → β) → E) (f : (ι → Option β) → ℂ)

def project (s : Finset ι) (z : ι → β) : s → β := fun i => z i.val

def complete (s : Finset ι) (t : β) (z : s → β) (i : ι) :=
  if h : i ∈ s then z ⟨i,h⟩ else t

def contribution (s : Finset ι) := ∑ z, anchored f s z • Y z

def test := ∑ z : ι → β, f (fun i => some (z i)) • Y z

open Classical in
def partialWord (s : Finset ι) := ExteriorRead.group (project (β:=β) s) Y

omit [NormedSpace ℂ E] in
theorem entire : partialWord Y ∅ (fun i => False.elim (Finset.not_mem_empty _ i.property)) =
    ∑ z, Y z := by
  classical
  unfold partialWord ExteriorRead.group
  congr 1
  apply Finset.filter_true_of_mem
  intro _ _
  funext i
  exact False.elim (Finset.not_mem_empty _ i.property)

theorem restrict_value (s : Finset ι) (t : β) :
    contribution Y f s =
      ∑ z : s → β, anchored f s (complete s t z) • partialWord Y s z := by
  classical
  rw [contribution,← Finset.sum_fiberwise univ (project (β:=β) s)]
  refine sum_congr rfl fun i _ => ?_
  unfold partialWord ExteriorRead.group
  rw [Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hj
  have k : ∀ x ∈ s, j x = complete s t (project s j) x := by
    intro x hx
    simp [complete,hx,project]
  rw [depends f s k]

theorem expansion : test Y f = ∑ s ∈ (univ : Finset ι).powerset, contribution Y f s := by
  simp only [test,contribution]
  rw [sum_comm (s:=(univ : Finset ι).powerset)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul,full]

theorem anchor_zero : contribution Y f ∅ = f (fun _ => none) • ∑ z, Y z := by
  rw [contribution,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [anchored,diff_empty,show restrictZero i ∅ = (fun _ => none) by
    funext x; simp [restrictZero]]

#print axioms Endpoint.project
#print axioms Endpoint.complete
#print axioms Endpoint.contribution
#print axioms Endpoint.test
#print axioms Endpoint.partialWord
#print axioms Endpoint.entire
#print axioms Endpoint.restrict_value
#print axioms Endpoint.expansion
#print axioms Endpoint.anchor_zero

end Endpoint
end
