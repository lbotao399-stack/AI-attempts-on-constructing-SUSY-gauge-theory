import Endpoint.Marginal

/-! Take the norm only after summing the unlabelled coordinates. The constant term is the uncut reading. -/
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

def price (t : β) (s : Finset ι) :=
  ∑ z : s → β, ‖anchored f s (complete s t z)‖ * ‖partialWord Y s z‖

def sublists (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (univ : Finset ι).powerset.erase ∅

theorem contribution_bound (t : β) (s : Finset ι) :
    ‖contribution Y f s‖ ≤ price Y f t s := by
  rw [restrict_value Y f s t]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [price,norm_smul]

theorem difference_bound (t : β) :
    ‖test Y f - f (fun _ => none) • ∑ z, Y z‖ ≤ ∑ s ∈ sublists ι, price Y f t s := by
  rw [expansion,← anchor_zero]
  have h : ∅ ∈ (univ : Finset ι).powerset := mem_powerset.mpr (empty_subset _)
  rw [← Finset.sum_erase_eq_sub h]
  exact (norm_sum_le _ _).trans (sum_le_sum fun s _ => contribution_bound _ _ _ s)

theorem summed_square (t : β) :
    ‖test Y f - f (fun _ => none) • ∑ z, Y z‖^2 ≤
      (sublists ι).card * ∑ s ∈ sublists ι, (price Y f t s)^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (difference_bound Y f t) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (sublists ι) (fun _ => (1:ℝ)) (price Y f t)

#print axioms Endpoint.price
#print axioms Endpoint.sublists
#print axioms Endpoint.contribution_bound
#print axioms Endpoint.difference_bound
#print axioms Endpoint.summed_square

end Endpoint
end
