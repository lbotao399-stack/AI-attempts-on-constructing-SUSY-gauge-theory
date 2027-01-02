import TargetThinOrders.TwoTails
import TargetThinOrders.Balance

/-! The boundary case of a vanishing low jet uses the right limit at zero. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
def Head (c : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range (k+2), c i

theorem Shape.edge (h : Shape c) : c k + c (k+1) ≤ Head c k := by
  rw [Head,sum_range_add,sum_range_succ,sum_range_one,Nat.add_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => h.nn _)

theorem Shape.head_nn (h : Shape c) : 0 ≤ Head c k :=
  sum_nonneg fun _ _ => h.nn _

theorem limit_head {n : ℕ} (hn : 0 < n)
    (v : ∀ i < k, c i = 0)
    (b : ∀ x : ℝ, 0 < x → x ≤ 1 → A*x^k ≤ ∑ i ∈ range (k+n), c i*x^i) :
    A ≤ c k := by
  let f := fun x : ℝ => ∑ j ∈ range n, c (k+j) * x^j
  have e : f 0 = c k := by
    unfold f
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp
    intro i _ hi
    rw [zero_pow hi,mul_zero]
  have hv : ∀ᶠ x in 𝓝[>] (0:ℝ), A ≤ f x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with x hx hy
    have px : 0 < x := hx
    have g := b x px (le_of_lt hy)
    rw [sum_range_add,sum_eq_zero (s := range k)
      (f := fun i => c i*x^i) (fun i hi => by rw [v i (mem_range.mp hi),zero_mul]),zero_add] at g
    apply le_of_mul_le_mul_right _ (pow_pos px k)
    refine g.trans_eq ?_
    unfold f
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [pow_add,mul_assoc,mul_comm (x^j)]
  have hc : Continuous f := by unfold f; fun_prop
  exact (ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)) hv).trans_eq e

end
end TargetThinOrders

#print axioms TargetThinOrders.Head
#print axioms TargetThinOrders.Shape.edge
#print axioms TargetThinOrders.Shape.head_nn
#print axioms TargetThinOrders.limit_head
