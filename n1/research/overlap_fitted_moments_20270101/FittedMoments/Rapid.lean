import FittedMoments.Cofinal

/-! Rapid decay is tested after multiplication by any cutoff power on the same trajectory. -/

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
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {tr : Trajectory} {f g : ℕ → ℝ}

theorem swift_smaller (h : Swift tr g) (b : ∀ᶠ N in atTop, f N ≤ g N) : Swift tr f := by
  intro u q ε p
  filter_upwards [h u q ε p,b] with N v m
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (abs_nonneg _)) v

theorem swift_times (h : Swift tr f) (b : Grows tr g) (q : ∀ N, 0 ≤ g N) :
    Swift tr (fun N => g N * f N) := by
  intro u v ε p
  filter_upwards [h _ (v.mul b) ε p] with N e
  simpa only [abs_mul,abs_of_nonneg (q N),mul_assoc] using e

theorem swift_small (h : Swift tr f) : ∀ᶠ N in atTop, f N ≤ 1 := by
  filter_upwards [h _ (growth_const tr 1) 1 one_pos] with N q
  simpa only [abs_one,one_mul] using q.le

theorem swift_grows (h : Swift tr f) (a : ∀ N, 0 ≤ f N) : Grows tr f :=
  (growth_const tr 1).mono ((swift_small h).mono fun N hN => ⟨a N,hN⟩)

end FittedMoments

#print axioms FittedMoments.swift_smaller
#print axioms FittedMoments.swift_times
#print axioms FittedMoments.swift_small
#print axioms FittedMoments.swift_grows
