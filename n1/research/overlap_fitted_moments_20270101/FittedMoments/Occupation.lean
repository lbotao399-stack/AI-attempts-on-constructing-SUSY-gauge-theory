import FittedMoments.Scan
import SeaDisk.SignedShare

/-! The acceptance test can be read from three occupation probabilities at any one positive mass. The original zero-mass divisor occurs through the empty outcome. -/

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

open Polynomial Finset

variable {n : ℕ} [NeZero n] {m β : ℝ}

theorem full_nonzero (hn : Even n) (β : ℝ) (p : 0 ≤ m) :
    denominator (n:=n) β m ≠ 0 := by
  apply norm_pos_iff.mp
  rw [← sea_sum hn β p]
  have e := single_le_sum (s:=range (pairCount n+1)) (f:=SeaDisk.weight n β m)
    (fun i _ => SeaDisk.weight_nn n β p i) (mem_range.mpr (Nat.succ_pos _))
  refine lt_of_lt_of_le ?_ e
  rw [SeaDisk.weight,coeff_zero_eq_eval_zero,sea_zero,pow_zero,mul_one]
  exact norm_pos_iff.mpr (every_denominator hn β)

theorem empty_positive (hn : Even n) (β : ℝ) (p : 0 ≤ m) :
    0 < probAt n β m 0 := by
  rw [prob_zero]
  exact div_pos (norm_pos_iff.mpr (every_denominator hn β))
    (norm_pos_iff.mpr (full_nonzero hn β p))

variable (r : ActualU1FiniteRegulator)

def atom (m : ℝ) (j : ℕ) := probAt r.geometry.n r.beta m j

theorem atom_formula (m : ℝ) (j : ℕ) :
    atom r m j = atom r m 0 * m^j * sizeAt r j := by
  rw [atom,order_identity r.geometry.even m j (every_denominator r.geometry.even r.beta),
    coeff_global r.geometry.even]
  have e : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  unfold atom sizeAt
  field_simp
  ring

theorem atoms (p : 0 ≤ m) :
    (∀ j, 0 ≤ atom r m j) ∧ (∑ j ∈ range (pairCount r.geometry.n + 1), atom r m j) = 1 ∧
      0 < atom r m 0 :=
  ⟨fun j => prob_nn _ _ p j,prob_sum r.geometry.even p (full_nonzero r.geometry.even _ p),
    empty_positive r.geometry.even _ p⟩

end FittedMoments

#print axioms FittedMoments.full_nonzero
#print axioms FittedMoments.empty_positive
#print axioms FittedMoments.atom_formula
#print axioms FittedMoments.atoms
