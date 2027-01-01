import FittedMoments.Sums

/-! All sublists use the same order, the same regulator and the same two positive coefficients. The dimension bound is respected when the fields are centered. -/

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

structure Window (r : ActualU1FiniteRegulator) (j : ℕ) : Prop where
  box : EvenBox r.geometry.n
  odd : Odd j
  reserve : Slack r.geometry.n (j+1)

def factor (r : ActualU1FiniteRegulator) (j : ℕ) := 1 + rate r j

variable {r : ActualU1FiniteRegulator} {d e j : ℕ} {B C : ℝ} {A F : Insertion r.geometry.n}

theorem rate_le (r : ActualU1FiniteRegulator) (j : ℕ) : rate r j ≤ factor r j :=
  le_add_of_nonneg_left zero_le_one

theorem factor_nn (r : ActualU1FiniteRegulator) (j : ℕ) : 0 ≤ factor r j :=
  (rate_nn r j).trans (rate_le r j)

theorem Budget.mean (u : Window r j) (p : Budget r d B A) (m : d ≤ 6*j) :
    ‖OrderedIndex.average r A‖ ≤ B * rate r j :=
  joint r u.box u.odd u.reserve p.good p.mem m p.total

theorem Budget.centered (u : Window r j) (p : Budget r d B A) (m : d ≤ 6*j) :
    Budget r d (factor r j * B) (center r A) := by
  have h := p.sub ((unit r d).scalar (p.mean u m))
  rw [mul_one,show B + B * rate r j = factor r j * B by unfold factor; ring] at h
  exact h

theorem Budget.anomaly (u : Window r j) (p : Budget r d B A) (m : d ≤ 6*j) :
    ‖bad r A‖ ≤ cost j * B * sizeAt r j :=
  integrated r u.box u.odd u.reserve.lower p.good p.mem m p.total

end FittedMoments

#print axioms FittedMoments.rate_le
#print axioms FittedMoments.factor_nn
#print axioms FittedMoments.Budget.mean
#print axioms FittedMoments.Budget.centered
#print axioms FittedMoments.Budget.anomaly
