import RatioGas.Charge

/-! Erase the chosen physical label from the alphabet. The powerset decomposition neither duplicates it nor inserts a factorial. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open scoped Classical
variable {I T : Type} [DecidableEq T] (A : I → Finset T) (S : Finset T) (z : T)
    {u v K : Finset I} {i : I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [DecidableEq I]

theorem marked (hi : i ∈ K) :
    ∑ v ∈ K.powerset, mark A S p i v = p i * forest A (S ∪ A i) p (K.erase i) := by
  have h (v : Finset I) (hv : v ∈ (K.erase i).powerset) : i ∉ v :=
    fun e => Finset.notMem_erase i K (Finset.mem_powerset.mp hv e)
  have r₁ : (∑ v ∈ (K.erase i).powerset, mark A S p i v) = 0 :=
    Finset.sum_eq_zero fun v hv => if_neg (h v hv)
  conv_lhs => rw [← Finset.insert_erase hi,Finset.sum_powerset_insert (Finset.notMem_erase i K)]
  rw [r₁,zero_add,forest,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [mark,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert (h v hv)]

include hp in
theorem delete (K : Finset I) :
    forest A (insert z S) p K ≤ forest A S p K +
      ∑ i ∈ K with z ∈ A i, p i * forest A (S ∪ A i) p (K.erase i) := by
  have h := Finset.sum_le_sum (s:=K.powerset) fun v hv =>
    charge A S z p hp (Finset.mem_powerset.mp hv)
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=K.powerset) (t:=K.filter (fun i => z ∈ A i))] at h
  refine h.trans_eq (congrArg (forest A S p K + ·) (Finset.sum_congr rfl fun i hi => ?_))
  exact marked A S p (Finset.mem_filter.mp hi).1

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.marked
#print axioms XuGap.RatioGas.delete
