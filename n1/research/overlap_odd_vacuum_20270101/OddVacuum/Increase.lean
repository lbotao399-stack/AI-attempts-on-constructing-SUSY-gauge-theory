import OddVacuum.Null
import SeaDisk.CoefficientFloor

/-! The fixed-field positive recurrence propagates support by two orders without averaging over gauge fields. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
namespace OddVacuum

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} {j : ℕ}

theorem bright_entry (he : Even n) (β : ℝ) (U : Config n) (j : ℕ) :
    ((SeaDisk.density β U).coeff j).re = ‖(SeaDisk.density β U).coeff j‖ := by
  conv_lhs => rw [axis_norm (density_bright he β U j),Complex.ofReal_re]

theorem lit (he : Even n) (β : ℝ) (U : Config n) (j : ℕ) :
    0 < ((SeaDisk.density β U).coeff j).re ↔ globalWeight β U j ≠ 0 := by
  rw [bright_entry he, norm_pos_iff, active_order]

theorem point_step (hn : EvenBox n) (h : globalWeight β U j ≠ 0)
    (t : (j:ℝ) < capacity n) : globalWeight β U (j+2) ≠ 0 := by
  have a := (lit (ThermalWords.box_even hn) _ _ _).mpr h
  have b := (mul_pos (sub_pos.mpr t) a).trans_le (density_step hn β U j)
  apply (lit (ThermalWords.box_even hn) _ _ _).mp
  exact pos_of_mul_pos_right b (by positivity)

theorem raise_two (hn : EvenBox n) (h : globalWeight β U j ≠ 0)
    (k : ℕ) (v : ((j+2*k:ℕ):ℝ) ≤ capacity n) :
    globalWeight β U (j+2*k) ≠ 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have u : ((j+2*k:ℕ):ℝ) < capacity n :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) v
    rw [show j+2*(k+1) = j+2*k+2 by omega]
    exact point_step hn (ih u.le) u

end OddVacuum

#print axioms OddVacuum.bright_entry
#print axioms OddVacuum.lit
#print axioms OddVacuum.point_step
#print axioms OddVacuum.raise_two
