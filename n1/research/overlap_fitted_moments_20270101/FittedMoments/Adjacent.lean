import FittedMoments.Finite

/-! An adjacent pair consists of one odd coefficient and the next even coefficient. The large constant in the finite estimate does not enter this test. -/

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

variable {r : ActualU1FiniteRegulator} {j k : ℕ}

def adjacent (r : ActualU1FiniteRegulator) (j k : ℕ) :=
  (1 + sizeAt r (j+1)) ^ k * sizeAt r j

def multiplier (j : ℕ) := 1 + cost j + cost (j+1)

theorem size_nn (r : ActualU1FiniteRegulator) (j : ℕ) : 0 ≤ sizeAt r j := norm_nonneg _

theorem adjacent_nn (r : ActualU1FiniteRegulator) (j k : ℕ) : 0 ≤ adjacent r j k :=
  mul_nonneg (pow_nonneg (add_nonneg zero_le_one (size_nn r _)) k) (size_nn r _)

theorem one_cost (j : ℕ) : 1 ≤ cost j := by
  have g : (1:ℝ) ≤ ((2*j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*j)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) g

theorem odd_le (r : ActualU1FiniteRegulator) (j k : ℕ) :
    sizeAt r j ≤ adjacent r j k :=
  le_mul_of_one_le_left (size_nn r _) (one_le_pow₀ (le_add_of_nonneg_right (size_nn r _)))

theorem adjacent_le (r : ActualU1FiniteRegulator) (j k : ℕ) :
    adjacent r j k ≤ mixed r j k := by
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by exact add_nonneg zero_le_one (size_nn r _)) ?_ k) (size_nn r _)
  unfold factor rate
  exact add_le_add_left ((le_mul_of_one_le_left (size_nn r _) (one_cost _)).trans
    (le_add_of_nonneg_left (mul_nonneg (cost_pos _).le (size_nn r _)))) _

theorem mixed_le (b : sizeAt r j ≤ 1) :
    mixed r j k ≤ multiplier j ^ k * adjacent r j k := by
  have h : factor r j ≤ multiplier j * (1+sizeAt r (j+1)) := by
    unfold factor rate multiplier
    nlinarith only [mul_le_mul_of_nonneg_left b (cost_pos j).le,
      (cost_pos (j+1)).le,size_nn r (j+1),mul_nonneg (cost_pos j).le (size_nn r (j+1))]
  rw [mixed,adjacent,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor_nn _ _) h k) (size_nn r _)

end FittedMoments

#print axioms FittedMoments.size_nn
#print axioms FittedMoments.adjacent_nn
#print axioms FittedMoments.one_cost
#print axioms FittedMoments.odd_le
#print axioms FittedMoments.adjacent_le
#print axioms FittedMoments.mixed_le
