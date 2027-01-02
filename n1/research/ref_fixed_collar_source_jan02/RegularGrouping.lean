import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open scoped BigOperators Classical
open Finset

/-! Grouping by the complete native address leaves the anchor-filtered
budget exactly unchanged, provided the support multiplier is determined
by that address. No new anchor multiplicity or tariff is allowed. -/
theorem grouped_anchor_fee {I H A : Type*} [Fintype I] [Fintype H]
    [DecidableEq H] [DecidableEq A]
    (addr : I → H) (anchor : H → A) (x : A)
    (weight : H → ℝ) (cost : I → ℝ) :
    (∑ h : H, if x=anchor h then
      weight h * (∑ i ∈ univ.filter fun i => addr i=h, cost i) else 0) =
    ∑ i : I, if x=anchor (addr i) then weight (addr i)*cost i else 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(univ : Finset I)) => mem_univ (addr i))]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : x=anchor h
  · rw [if_pos hh,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi=>?_
    simp only [(Finset.mem_filter.mp hi).2, hh, if_true]
  · rw [if_neg hh]
    symm
    exact Finset.sum_eq_zero fun i hi=> by simp only [(Finset.mem_filter.mp hi).2,hh,if_false]

#print axioms grouped_anchor_fee
