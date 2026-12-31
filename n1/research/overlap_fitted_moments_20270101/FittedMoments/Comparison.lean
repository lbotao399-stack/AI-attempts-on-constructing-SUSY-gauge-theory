import FittedMoments.Adjacent
import FittedMoments.Rapid
import FittedMoments.Ladder

/-! For every fixed exponent, the adjacent product has exactly the required asymptotic strength. It also controls lower orders on both parities. -/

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

variable {tr : Trajectory} {i j k l : ℕ}

theorem swift_mixed_iff :
    Swift tr (fun N => mixed (regulator tr i N) j k) ↔
      Swift tr (fun N => adjacent (regulator tr i N) j k) := by
  refine ⟨fun h => swift_smaller h (Eventually.of_forall fun _ => adjacent_le _ _ _),fun h => ?_⟩
  have b : Swift tr (fun N => sizeAt (regulator tr i N) j) :=
    swift_smaller h (Eventually.of_forall fun _ => odd_le _ _ k)
  have u : 0 ≤ multiplier j := add_nonneg (add_nonneg zero_le_one (cost_pos _).le) (cost_pos _).le
  apply swift_smaller (swift_times h (growth_const tr (multiplier j ^ k)) (fun _ => pow_nonneg u _))
  exact (swift_small b).mono fun _ e => mixed_le e

theorem adjacent_mono (r : ActualU1FiniteRegulator) {h : ℕ}
    (w : Window r l) (a : j ≤ l) (p : Odd j) (q : k ≤ h) :
    adjacent r j k ≤ adjacent r l h := by
  have m := w.odd
  obtain ⟨s,es⟩ := p
  obtain ⟨t,et⟩ := m
  have b := size_ladder w.box w.reserve.lower a (by omega)
  have c := size_ladder w.box w.reserve (show j+1 ≤ l+1 by omega) (by omega)
  refine mul_le_mul ?_ b (size_nn _ _) (pow_nonneg (add_nonneg zero_le_one (size_nn _ _)) _)
  exact (pow_le_pow_left₀ (add_nonneg zero_le_one (size_nn _ _)) (add_le_add_left c 1) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (size_nn _ _)) q)

theorem lower_order {h : ℕ} (p : Odd j) (m : Odd l) (a : j ≤ l) (q : k ≤ h)
    (b : Swift tr (fun N => adjacent (regulator tr i N) l h)) :
    Swift tr (fun N => adjacent (regulator tr i N) j k) := by
  apply swift_smaller b
  filter_upwards [available tr i (l+1)] with N c
  exact adjacent_mono _ ⟨c.1,m,c.2⟩ a p q

end FittedMoments

#print axioms FittedMoments.swift_mixed_iff
#print axioms FittedMoments.adjacent_mono
#print axioms FittedMoments.lower_order
