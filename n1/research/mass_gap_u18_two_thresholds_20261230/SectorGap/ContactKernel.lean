import SectorGap.ContactSteps
import XuGap.ActualU2SpinReality

/-!
# Transporting the contact matrix

The bilinear is complex-linear in each row. Its right matrix is
transposed. The minus sign on a single transposed difference reverses
the sign of the equal-direction backtrack.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality
open LatticeGap LatticeDag.Ordered
open scoped Matrix
namespace SectorGap.LocalOrder
variable {n : ℕ} [NeZero n]

theorem rows (F G : Op n) (i j : Slot n) :
    order (row (F i) * row (G j)) =
      row (F i) * row (G j) - (F * (contact (n := n)) * Gᵀ) i j • (1 : Obs n) := by
  simp only [row,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,map_sum,
    map_smul,pair,smul_sub,Finset.sum_sub_distrib,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.smul_sum,Finset.sum_smul,smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

def bounce (μ ν : Fin 4) : ℂ := if μ = ν then -(1/2:ℂ) else 0

theorem equal_site (hn : 3 ≤ n) (U : Config n) (μ ν : Fin 4)
    (i j : Slot n) (e : j.1 = i.1) :
    (wilsonDiff U μ * wilsonDiff U ν) i j = bounce μ ν * (1 : Op n) i j := by
  unfold bounce
  split
  · subst ν
    exact backtrack hn U μ i j e
  rename_i ne
  rw [zero_mul,crossed (by omega) U ne i j e]

theorem commute (U : Config n) (μ : Fin 4) :
    wilsonDiff U μ * (contact (n := n)) = (contact (n := n)) * wilsonDiff U μ :=
  (liftSpin_diff_commute chargeSpin U μ).symm

theorem two (hn : 3 ≤ n) (U : Config n) (μ ν : Fin 4)
    (i j : Slot n) (e : j.1 = i.1) :
    ((contact (n := n)) * (wilsonDiff U μ * wilsonDiff U ν)) i j = bounce μ ν * (contact (n := n)) i j := by
  calc
    _ = ((contact (n := n)) * (bounce μ ν • (1 : Op n))) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i.1 = k.1
      · rw [equal_site hn U μ ν k j (e.trans h),Matrix.smul_apply,smul_eq_mul]
      rw [apart i k h,zero_mul,zero_mul]
    _ = _ := by rw [mul_smul_comm,mul_one,Matrix.smul_apply,smul_eq_mul]

theorem left_two (hn : 3 ≤ n) (U : Config n) (μ ν : Fin 4)
    (i j : Slot n) (e : j.1 = i.1) :
    (spinDiffs U [μ,ν] * (contact (n := n)) * (spinDiffs U [])ᵀ) i j = bounce μ ν * (contact (n := n)) i j := by
  change (wilsonDiff U μ * (wilsonDiff U ν * 1) * (contact (n := n)) * (1 : Op n)ᵀ) i j = _
  rw [Matrix.transpose_one,mul_one,mul_one,mul_assoc,commute,← mul_assoc,commute,
    mul_assoc,two hn U μ ν i j e]

theorem right_two (hn : 3 ≤ n) (U : Config n) (μ ν : Fin 4)
    (i j : Slot n) (e : j.1 = i.1) :
    (spinDiffs U [] * (contact (n := n)) * (spinDiffs U [μ,ν])ᵀ) i j = bounce ν μ * (contact (n := n)) i j := by
  simp only [spinDiffs,List.foldr_cons,List.foldr_nil,mul_one,one_mul]
  rw [Matrix.transpose_mul,diff_transpose,diff_transpose,
    neg_mul_neg,two hn U ν μ i j e]

theorem one_each (hn : 3 ≤ n) (U : Config n) (μ ν : Fin 4)
    (i j : Slot n) (e : j.1 = i.1) :
    (spinDiffs U [μ] * (contact (n := n)) * (spinDiffs U [ν])ᵀ) i j = -(bounce μ ν * (contact (n := n)) i j) := by
  simp only [spinDiffs,List.foldr_cons,List.foldr_nil,mul_one]
  rw [diff_transpose,mul_neg,Matrix.neg_apply,commute,mul_assoc,
    two hn U μ ν i j e]

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.rows
#print axioms SectorGap.LocalOrder.equal_site
#print axioms SectorGap.LocalOrder.commute
#print axioms SectorGap.LocalOrder.two
#print axioms SectorGap.LocalOrder.left_two
#print axioms SectorGap.LocalOrder.right_two
#print axioms SectorGap.LocalOrder.one_each
