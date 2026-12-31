import OddVacuum.Readout

/-! The detecting polynomial is an arbitrary ordered test in the degree filtration. No realization by a particular physical label is inferred. -/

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

variable (r : ActualU1FiniteRegulator) {d : ℕ}

def Changes (r : ActualU1FiniteRegulator) (d : ℕ) (U : r.gaugeConfig) : Prop :=
  gaugeDensity r.beta U ≠ 0 ∧ ∃ A ∈ room r.geometry.n d,
    berezin U 0 (order (twist _ Complex.I A)) ≠ berezin U 0 (order A)

theorem changes_iff (hn : EvenBox r.geometry.n) (t : 6 ≤ d)
    (c : (lastOdd d : ℝ) ≤ capacity r.geometry.n) (U : r.gaugeConfig) :
    Changes r d U ↔ globalWeight r.beta U (lastOdd d) ≠ 0 := by
  rw [local_visible r U hn t c]
  exact and_congr_right fun h => (detect r U h d).symm

theorem observable_iff (hn : EvenBox r.geometry.n) (t : 6 ≤ d)
    (c : (lastOdd d : ℝ) ≤ capacity r.geometry.n) :
    0 < (globalMoment r.geometry.n r.beta (lastOdd d)).re ↔ ∃ U, Changes r d U := by
  rw [strict_order r.geometry.even, ne_eq,
    order_zero r.geometry.even (every_denominator r.geometry.even r.beta),not_forall]
  exact exists_congr fun U => (changes_iff r hn t c U).symm

theorem subcritical (u : d < 6) (U : r.gaugeConfig) : ¬ Changes r d U := by
  rintro ⟨h,b⟩
  exact (Nat.not_le.mpr u) (band_iff.mp ((detect r U h d).mpr b)).1

end OddVacuum

#print axioms OddVacuum.changes_iff
#print axioms OddVacuum.observable_iff
#print axioms OddVacuum.subcritical
