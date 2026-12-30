import Mathlib

/-! Retain the magnitude of every selected strong fine plaquette in the label sum. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {ι : Type*}


def strongCost (t r : ℝ) : ℝ := if t < r then t*r else 0

def coupon (z : ℝ) (y : ι → ℝ) (i : ι) := Real.exp (z * y i) - 1

theorem strong_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : 0 ≤ strongCost t r := by
  unfold strongCost
  split
  · exact mul_nonneg ht (ht.trans (le_of_lt ‹t < r›))
  · exact le_rfl

theorem label_sum (H : Finset ι) (y : ι → ℝ) (z : ℝ) :
    (∑ S ∈ H.powerset, ∏ i ∈ S, coupon z y i) =
      Real.exp (z * ∑ i ∈ H, y i) := by
  rw [← Finset.prod_one_add, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold coupon
  ring

theorem label_abs {H : Finset ι} {y : ι → ℝ} {z : ℝ}
    (hy : ∀ i ∈ H, 0 ≤ y i) (hz : 0 ≤ z) :
    (∑ S ∈ H.powerset, ∏ i ∈ S, |coupon z y i|) =
      Real.exp (z * ∑ i ∈ H, y i) := by
  rw [← label_sum]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.prod_congr rfl
  intro i hi
  apply abs_of_nonneg
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg hz (hy i (Finset.mem_powerset.mp hS hi))))

theorem count_once [DecidableEq ι] {H A : Finset ι} {r : ι → ℝ} {t δ : ℝ}
    (ht : 0 ≤ t) (hδ : 2*δ ≤ 1)
    (ha : ∀ i ∈ H, i ∉ A → r i ≤ 2*δ*t) (z : ℝ) :
    (∑ S ∈ (H ∩ A).powerset, ∏ i ∈ S, coupon z (fun i => strongCost t (r i)) i) =
      Real.exp (z * ∑ i ∈ H, strongCost t (r i)) := by
  rw [label_sum]
  congr 2
  apply Finset.sum_subset Finset.inter_subset_left
  intro i hi h
  have ha' := ha i hi (fun h' => h (Finset.mem_inter.mpr ⟨hi,h'⟩))
  have hh : r i ≤ t := ha'.trans (mul_le_of_le_one_left ht hδ)
  exact if_neg (not_lt.mpr hh)

#print axioms XuGap.LocalIndex.strongCost
#print axioms XuGap.LocalIndex.coupon
#print axioms XuGap.LocalIndex.strong_nonneg
#print axioms XuGap.LocalIndex.label_sum
#print axioms XuGap.LocalIndex.label_abs
#print axioms XuGap.LocalIndex.count_once

end XuGap.LocalIndex
end
