import FittedMoments.Three

/-! The same comparison with no explicit powers of mass on the measured probabilities. Its passage to the fixed-order test requires a lower bound on the measurement mass. -/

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

variable {r : ActualU1FiniteRegulator} {m : ℝ} {j : ℕ}

def tilted (r : ActualU1FiniteRegulator) (m : ℝ) (j : ℕ) :=
  m^j * sizeAt r j

def score (r : ActualU1FiniteRegulator) (m : ℝ) (j : ℕ) :=
  (1+tilted r m (j+1))^j * tilted r m j

def observedAt (r : ActualU1FiniteRegulator) (m : ℝ) (j : ℕ) : Prop :=
  (atom r m 0 + atom r m (j+1))^j * atom r m j ≤ atom r m 0 ^ (j+1)

theorem tilted_nn (r : ActualU1FiniteRegulator) (p : 0 ≤ m) (j : ℕ) :
    0 ≤ tilted r m j := mul_nonneg (pow_nonneg p _) (size_nn _ _)

theorem score_iff (r : ActualU1FiniteRegulator) (p : 0 < m) (j : ℕ) :
    observedAt r m j ↔ score r m j ≤ 1 := by
  have e : 0 < atom r m 0 := (atoms r p.le).2.2
  have h : 0 < atom r m 0 ^ j * atom r m 0 := by positivity
  have q : ∀ k, atom r m k = atom r m 0 * tilted r m k := fun k =>
    (atom_formula r m k).trans (mul_assoc _ _ _)
  unfold observedAt
  rw [q j,q (j+1),show atom r m 0 + atom r m 0 * tilted r m (j+1) =
    atom r m 0 * (1+tilted r m (j+1)) by ring, mul_pow,
    mul_mul_mul_comm,pow_succ]
  conv_lhs => rhs; rw [← mul_one (atom r m 0 ^ j * atom r m 0)]
  exact ⟨fun g => le_of_mul_le_mul_left g h,fun g => mul_le_mul_of_nonneg_left g h.le⟩

theorem tilted_le (r : ActualU1FiniteRegulator) (p : 0 ≤ m) (b : m ≤ 1) (j : ℕ) :
    tilted r m j ≤ sizeAt r j :=
  mul_le_of_le_one_left (size_nn _ _) (pow_le_one₀ p b)

theorem score_le (r : ActualU1FiniteRegulator) (p : 0 ≤ m) (b : m ≤ 1) (j : ℕ) :
    score r m j ≤ adjacent r j j :=
  mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (tilted_nn _ p _))
    (add_le_add_left (tilted_le _ p b _) _) j) (tilted_le _ p b _)
    (tilted_nn _ p _) (pow_nonneg (add_nonneg zero_le_one (size_nn _ _)) _)

end FittedMoments

#print axioms FittedMoments.tilted_nn
#print axioms FittedMoments.score_iff
#print axioms FittedMoments.tilted_le
#print axioms FittedMoments.score_le
