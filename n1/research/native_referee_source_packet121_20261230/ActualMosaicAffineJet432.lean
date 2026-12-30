import YM.Lattice.Box
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset
namespace YM.CF.ActualMosaic
open YM.Lattice

noncomputable def orderedWeight (i j : Axis) : ℝ := by
  classical
  exact ∑ o : Order, if o.symm i < o.symm j then 1 else 0

lemma orderedWeight_swap (i j : Axis) : orderedWeight i j = orderedWeight j i := by
  unfold orderedWeight
  classical
  let e : Order ≃ Order :=
    { toFun := fun o => o.trans (Equiv.swap i j)
      invFun := fun o => o.trans (Equiv.swap i j)
      left_inv := by intro o; ext a; simp
      right_inv := by intro o; ext a; simp }
  calc
    _ = ∑ o : Order, if (e o).symm i < (e o).symm j then (1:ℝ) else 0 :=
      (Equiv.sum_comp e (fun o : Order => if o.symm i < o.symm j then (1:ℝ) else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro o ho
      simp [e]

noncomputable def affineArea (d : Axis → ℝ) (F : Axis → Axis → ℝ) (o : Order) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, if o.symm i < o.symm j then d i * d j * F i j else 0

theorem affineArea_sum_zero (d : Axis → ℝ) (F : Axis → Axis → ℝ)
    (hF : ∀ i j, F j i = -F i j) : ∑ o : Order, affineArea d F o = 0 := by
  classical
  let f (o : Order) (i j : Axis) : ℝ := if o.symm i < o.symm j then d i * d j * F i j else 0
  have hs (i j : Axis) : ∑ o : Order, f o i j = orderedWeight i j * (d i * d j * F i j) := by
    unfold f orderedWeight
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro o ho
    split_ifs <;> simp
  change ∑ o : Order, ∑ i : Axis, ∑ j : Axis, f o i j = 0
  have hswap : (∑ o : Order, ∑ i : Axis, ∑ j : Axis, f o i j) =
      ∑ i : Axis, ∑ j : Axis, ∑ o : Order, f o i j := by
    calc
      _ = ∑ i : Axis, ∑ o : Order, ∑ j : Axis, f o i j := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        exact sum_comm
  rw [hswap]
  simp_rw [hs]
  let g (i j : Axis) : ℝ := orderedWeight i j * (d i * d j * F i j)
  change ∑ i : Axis, ∑ j : Axis, g i j = 0
  have hg (i j : Axis) : g j i = - g i j := by
    unfold g
    rw [orderedWeight_swap j i, hF i j, mul_neg, mul_neg, mul_comm (d j) (d i)]
  have he : (∑ i : Axis, ∑ j : Axis, g i j) = -(∑ i : Axis, ∑ j : Axis, g i j) := by
    calc
      _ = ∑ i : Axis, ∑ j : Axis, g j i := sum_comm
      _ = ∑ i : Axis, ∑ j : Axis, -g i j := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        exact hg i j
      _ = _ := by simp only [sum_neg_distrib]
  linarith

#print axioms orderedWeight_swap
#print axioms affineArea_sum_zero
end YM.CF.ActualMosaic
