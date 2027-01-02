import RatioGas.Attached

/-! Count every optional physical label at most once. An arbitrary available hit pays the current set when it loses its last connection at the exposed site. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open scoped Classical
variable {I T : Type} [DecidableEq T] (A : I → Finset T) (S : Finset T) (z : T)
    {u v K : Finset I} {i : I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)

def bill (v : Finset I) := if attached A S v then ∏ i ∈ v, p i else 0

def forest (K : Finset I) := ∑ v ∈ K.powerset, bill A S p v

omit [DecidableEq T] in
include hp in
theorem nonneg (v : Finset I) : 0 ≤ bill A S p v := by
  unfold bill
  split
  · exact Finset.prod_nonneg fun i _ => hp i
  exact le_rfl

omit [DecidableEq T] in
theorem vacant (K : Finset I) : forest A ∅ p K = 1 := by
  simp [forest,bill,none]

variable [DecidableEq I]

def mark (i : I) (v : Finset I) :=
  if i ∈ v then p i * bill A (S ∪ A i) p (v.erase i) else 0

include hp in
theorem mark_nn (i : I) (v : Finset I) : 0 ≤ mark A S p i v := by
  unfold mark
  split
  · exact mul_nonneg (hp i) (nonneg A _ p hp _)
  exact le_rfl

include hp in
theorem charge (hv : v ⊆ K) :
    bill A (insert z S) p v ≤ bill A S p v +
      ∑ i ∈ K with z ∈ A i, mark A S p i v := by
  have nn := nonneg A S p hp v
  have mn := fun i (_ : i ∈ K.filter (fun i => z ∈ A i)) => mark_nn A S p hp i v
  by_cases h : attached A (insert z S) v
  · by_cases ex : ∃ i ∈ v, z ∈ A i
    · obtain ⟨i,hi,g⟩ := ex
      refine le_add_of_nonneg_of_le nn (le_trans ?_ (Finset.single_le_sum mn
        (Finset.mem_filter.mpr ⟨hv hi,g⟩)))
      rw [bill,if_pos h,mark,if_pos hi,bill,if_pos (erase A S z h g),
        Finset.mul_prod_erase v p hi]
    push Not at ex
    rw [bill,if_pos h,bill,if_pos (shrink A S z h ex)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg mn)
  rw [bill,if_neg h]
  exact add_nonneg nn (Finset.sum_nonneg mn)

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.bill
#print axioms XuGap.RatioGas.forest
#print axioms XuGap.RatioGas.nonneg
#print axioms XuGap.RatioGas.vacant
#print axioms XuGap.RatioGas.mark
#print axioms XuGap.RatioGas.mark_nn
#print axioms XuGap.RatioGas.charge
