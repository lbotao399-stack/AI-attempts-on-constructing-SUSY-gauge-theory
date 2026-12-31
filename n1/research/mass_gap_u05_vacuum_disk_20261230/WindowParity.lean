import SeaDisk.Window

/-! An initial interval of strictly positive even contact moments, and the odd class when the two-dimensional kernel occurs. -/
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

theorem above_first (hn : EvenBox n) (β : ℝ) (e : globalMoment n β j ≠ 0)
    (h : ((j+2*k:ℕ):ℝ) ≤ capacity n) : globalMoment n β (j+2*k) ≠ 0 := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    have t : ((j+2*k:ℕ):ℝ) < capacity n :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) h
    rw [show j+2*(k+1) = j+2*k+2 by omega]
    exact moment_next hn β t (ih t.le)

theorem even_window (hn : EvenBox n) (β : ℝ) (e : Even j)
    (h : (j:ℝ) ≤ capacity n) : 0 < (globalMoment n β j).re := by
  obtain ⟨k,rfl⟩ := e
  have z : globalMoment n β 0 ≠ 0 := by rw [moment_zero (box_even hn)]; exact one_ne_zero
  rw [strict_order (box_even hn),← two_mul,← zero_add (2*k)]
  exact above_first hn β z (by rw [zero_add,two_mul]; exact h)

theorem odd_window (hn : EvenBox n) (β : ℝ) (p : RankTwo n) (e : Odd j)
    (h : (j:ℝ) ≤ capacity n) : 0 < (globalMoment n β j).re := by
  obtain ⟨k,rfl⟩ := e
  rw [strict_order (box_even hn),add_comm]
  exact above_first hn β ((rank_test (box_even hn) _).mpr p) (by rw [add_comm]; exact h)

#print axioms SeaDisk.above_first
#print axioms SeaDisk.even_window
#print axioms SeaDisk.odd_window

end SeaDisk
end
