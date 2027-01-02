import ExactContacts.SeamDeficit
import ExactContacts.LogSample
import ExactContacts.PackingTrial

/-!
# All local penalties paid by a single tilt of the physical action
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

theorem penalty_sum (x : Site n) (m : ℕ) (β : ℝ) (U : Config n) :
    (∑ z, penalty β x m ((shift z).cfg U)) =
      (cube x m).card * ((β+1) * deficit false U) := by
  have e (y : Site n) : (∑ z, siteAction y ((shift z).cfg U)) = deficit false U := by
    simp_rw [←site_move_cost,shift_site]
    exact (Equiv.sum_comp (Equiv.addLeft y) (fun w => siteAction w U)).trans (site_sum U)
  simp only [penalty,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [e,Finset.sum_const,nsmul_eq_mul]
  ring

def debit (m : ℕ) : ℝ := 1/(4*capacity m)

theorem debit_pos (m : ℕ) : 0 < debit m := by unfold debit capacity; positivity

theorem penalty_total (P : Bool) (x : Site n) (m : ℕ) (g : 1 ≤ β) (k : β ≤ (n:ℝ)^2)
    (U : Config n) :
    (∑ z, debit m * penalty β x m ((shift z).cfg (periodic P U))) ≤
      (n:ℝ)^4 + β/2 * deficit P U := by
  have a : debit m * ((cube x m).card:ℝ) ≤ 1/4 := by
    rw [debit,one_div,inv_mul_le_iff₀ (by unfold capacity;positivity)]
    exact (Nat.cast_le.mpr (cube_card x m)).trans_eq (by ring)
  have r := deficit_nonneg false (periodic P U)
  rw [←Finset.mul_sum,penalty_sum,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (β+1)*deficit false (periodic P U))).trans ?_
  rw [←mul_assoc]
  have d : 1/4*(β+1) ≤ β/2 := by linarith
  have e := mul_le_mul d (seam_deficit P U) r (by positivity)
  exact e.trans (by linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (n:ℝ))])

end ExactContacts.Fluctuation
