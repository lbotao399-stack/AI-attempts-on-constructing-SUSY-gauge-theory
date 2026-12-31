import FittedMoments.Comparison

/-! A one-sided finite test on an odd order. The order in the search can be chosen after seeing the regulator, but before any field is drawn. -/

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

/-- For each fixed odd order ask only for eventual boundedness by one. -/
def Check (tr : Trajectory) : Prop :=
  ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, ∀ᶠ N in atTop, adjacent (regulator tr i N) j j ≤ 1

def Passes (r : ActualU1FiniteRegulator) (b : ℕ) : Prop :=
  ∃ l : ℕ, b ≤ l ∧ Window r l ∧ adjacent r l l ≤ 1

def Scan (tr : Trajectory) : Prop :=
  ∀ b, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Passes (regulator tr i N) b

theorem scan_of_check (h : Check tr) : Scan tr := by
  intro b
  let j := 2*b+1
  have o : Odd j := ⟨_,rfl⟩
  filter_upwards [h j o] with i g
  filter_upwards [g,available tr i (j+1)] with N a c
  exact ⟨j,by unfold j; omega,⟨c.1,o,c.2⟩,a⟩

theorem scan_bound (h : Scan tr) (j k : ℕ) (o : Odd j) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, adjacent (regulator tr i N) j k ≤ 1 := by
  filter_upwards [h (max j k)] with i q
  filter_upwards [q] with N g
  obtain ⟨l,a,c,p⟩ := g
  exact (adjacent_mono _ c ((le_max_left _ _).trans a) o ((le_max_right _ _).trans a)).trans p

theorem scan_iff (tr : Trajectory) : Scan tr ↔ Check tr :=
  ⟨fun h j o => scan_bound h j j o,scan_of_check⟩

end FittedMoments

#print axioms FittedMoments.scan_of_check
#print axioms FittedMoments.scan_bound
#print axioms FittedMoments.scan_iff
