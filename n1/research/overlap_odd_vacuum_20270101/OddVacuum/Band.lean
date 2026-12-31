import OddVacuum.Rank

/-! The largest odd order completely visible at a given dimension, and the smallest odd order covering all slot lengths at that dimension. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
namespace OddVacuum

/-- Used only for dimensions at least six, in half-units. -/
def lastOdd (d : ℕ) := 2*((d-6)/12)+1

/-- The smallest odd j with d ≤ 6*j. -/
def cover (d : ℕ) := 2*((d+5)/12)+1

theorem odd_last (d : ℕ) : Odd (lastOdd d) := ⟨_,rfl⟩

theorem odd_cover (d : ℕ) : Odd (cover d) := ⟨_,rfl⟩

theorem last_iff {d j : ℕ} (t : 6 ≤ d) (h : Odd j) :
    6*j ≤ d ↔ j ≤ lastOdd d := by
  obtain ⟨k,rfl⟩ := h
  unfold lastOdd
  omega

theorem cover_iff {d j : ℕ} (h : Odd j) : d ≤ 6*j ↔ cover d ≤ j := by
  obtain ⟨k,rfl⟩ := h
  unfold cover
  omega

theorem band_iff {d m : ℕ} :
    visible d m ↔ 6 ≤ d ∧ m % 4 = 2 ∧ m ≤ 2*lastOdd d := by
  unfold visible lastOdd
  omega

theorem cover_gap (d : ℕ) :
    cover d = lastOdd d ∨ cover d = lastOdd d + 2 := by
  unfold cover lastOdd
  omega

end OddVacuum

#print axioms OddVacuum.odd_last
#print axioms OddVacuum.odd_cover
#print axioms OddVacuum.last_iff
#print axioms OddVacuum.cover_iff
#print axioms OddVacuum.band_iff
#print axioms OddVacuum.cover_gap
