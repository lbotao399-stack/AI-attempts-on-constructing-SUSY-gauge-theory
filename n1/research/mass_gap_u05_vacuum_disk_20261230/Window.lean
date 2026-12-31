import SeaDisk.MomentFloor
import SeaDisk.OnePoint

/-! Iterate the coefficient lower bound along each parity class, starting at any admitted order. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem moment_zero (he : Even n) (β : ℝ) :
    globalMoment n β 0 = 1 := by
  rw [← global_jet,jetAt,coeff_zero_eq_eval_zero,relative_value,sea_zero,
    div_self (every_denominator he β)]
  simp

theorem second_floor (hn : EvenBox n) (β : ℝ) :
    capacity n ≤ (globalMoment n β 2).re := by
  simpa [moment_zero (box_even hn)] using moment_step hn β 0

theorem moment_ladder (hn : EvenBox n) (β : ℝ) (j k : ℕ)
    (h : (((j+2*k:ℕ):ℝ)) ≤ capacity n) :
    (∏ l ∈ range k, ((((j+2*l:ℕ):ℝ))+1) * (capacity n - ((j+2*l:ℕ):ℝ))) *
      (globalMoment n β j).re ≤ (globalMoment n β (j+2*k)).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u := (Nat.cast_le (α:=ℝ)).mpr (show j+2*k ≤ j+2*(k+1) by omega)
    have v := u.trans h
    rw [prod_range_succ,mul_right_comm,show j+2*(k+1) = j+2*k+2 by omega,mul_comm]
    exact (mul_le_mul_of_nonneg_left (ih v)
      (mul_nonneg (by positivity) (sub_nonneg.mpr v))).trans (moment_step hn β (j+2*k))

theorem moment_next (hn : EvenBox n) (β : ℝ) (u : (j:ℝ) < capacity n)
    (e : globalMoment n β j ≠ 0) : globalMoment n β (j+2) ≠ 0 := by
  have a := (strict_order (box_even hn) _ _).mpr e
  apply (strict_order (box_even hn) β _).mp
  exact (mul_pos (mul_pos (by positivity) (sub_pos.mpr u)) a).trans_le (moment_step hn β j)

#print axioms SeaDisk.moment_zero
#print axioms SeaDisk.second_floor
#print axioms SeaDisk.moment_ladder
#print axioms SeaDisk.moment_next

end SeaDisk
end
