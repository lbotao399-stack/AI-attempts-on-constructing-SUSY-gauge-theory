import ExactContacts.FluxCorner

/-!
# The exact surface allowance for passing to the periodic link variables
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
open scoped Classical

theorem corner_loss (P : Bool) (U : Config n) (x : Site n) (i j : Fin 4) :
    (if i < j then ‖1-plaquette (periodic P U) x i j‖^2/2 else 0) ≤
      (if i < j then ‖1-Curvature.face P U x i j‖^2/2 else 0) +
        (if corner x then if i = 0 then if j = 1 then 2 else 0 else 0 else 0) := by
  by_cases l : i < j
  · rw [if_pos l,if_pos l]
    by_cases a : corner x
    · rw [if_pos a]
      by_cases b : i=0 ∧ j=1
      · obtain ⟨rfl,rfl⟩ := b
        rw [if_pos rfl,if_pos rfl,LatticeMove.plaquette_eq]
        have h : ‖(1:Mat2) - fundamental (LatticeMove.plaq (periodic P U) x 0 1)‖ ≤ 2 :=
          (norm_sub_le _ _).trans_eq (by rw [norm_one,fund_norm_one];norm_num)
        exact le_trans (by linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2] :
          ‖(1:Mat2) - fundamental (LatticeMove.plaq (periodic P U) x 0 1)‖^2 / 2 ≤ 2)
          (le_add_of_nonneg_left (by positivity))
      rw [periodic_other P U x l b]
      exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
    rw [periodic_face P U x a l.ne,if_neg a,add_zero]
  rw [if_neg l,if_neg l]
  split_ifs <;> norm_num

theorem seam_deficit (P : Bool) (U : Config n) :
    deficit false (periodic P U) ≤ deficit P U + 2*(n:ℝ)^2 := by
  rw [←site_sum,deficit_eq]
  unfold siteAction
  refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => corner_loss P U x i j) ?_
  simp only [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  have c (x : Site n) :
      (∑ i : Fin 4, ∑ j : Fin 4, if corner x then if i = 0 then
        if j = 1 then (2:ℝ) else 0 else 0 else 0) = if corner x then 2 else 0 := by
    by_cases e : corner x <;> simp [e]
  simp_rw [c,←Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast corner_count n) (by norm_num)

end ExactContacts.Fluctuation
