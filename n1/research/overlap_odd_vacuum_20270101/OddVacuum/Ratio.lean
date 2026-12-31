import OddVacuum.Evaluate
import OddVacuum.Capacity
import OddVacuum.Increase

/-! At a fixed physical configuration the density has imaginary roots and is oriented positively. The volume lower bound makes a balanced mass at most one. -/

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
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} {j : ℕ}

theorem real_val (he : Even n) (β : ℝ) (U : Config n) {m : ℝ} (p : 0 < m) (b : m ≤ 1) :
    ((SeaDisk.density β U).eval (m:ℂ)).re = seaDensity β m U := by
  rw [density_value,bare_real,← sea_val he p b β U,Complex.ofReal_re]

theorem original_stride (he : Even n) (a : gaugeDensity β U ≠ 0) :
    Stride (entries (SeaDisk.density β U)) := by
  apply axis_stride (density_mirror he a) (density_axis he a)
  rw [← Complex.ofReal_one,density_value,bare_real,← sea_val he zero_lt_one le_rfl]
  exact pos_real (sea_pos β 1 U)

theorem two_dominates (hn : EvenBox n) (h : Slack n j) (β : ℝ) (U : Config n) :
    entries (SeaDisk.density β U) j ≤ 2 * entries (SeaDisk.density β U) (j+2) := by
  have a := entries_nn (density_bright (box_even hn) β U)
  have l : (j:ℝ)+2 ≤ capacity n - (j:ℝ) := by unfold Slack at h; linarith
  have q := mul_le_mul_of_nonneg_right l (a j)
  have r := q.trans (density_step hn β U j)
  have v : entries (SeaDisk.density β U) j ≤ entries (SeaDisk.density β U) (j+2) :=
    le_of_mul_le_mul_left r (by positivity)
  linarith [a (j+2)]

end OddVacuum

#print axioms OddVacuum.real_val
#print axioms OddVacuum.original_stride
#print axioms OddVacuum.two_dominates
