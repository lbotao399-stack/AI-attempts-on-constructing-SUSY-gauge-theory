import FittedMoments.Scaled
import FittedMoments.Gain

/-! A step of two orders pays the squared mass times four inverse powers of the spacing. The estimate is simultaneous in the positive measurement mass. -/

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

theorem scaled_gain (tr : Trajectory) (j t : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ m : ℝ, 0 < m →
      (m * scale tr N ^ 2) ^ (2*t) * tilted (regulator tr i N) m j ≤
      tilted (regulator tr i N) m (j+2*t) := by
  filter_upwards [paid_ladder tr j t] with i u
  filter_upwards [u] with N q
  intro m p
  have s := mul_le_mul_of_nonneg_left q (pow_nonneg p.le (j+2*t))
  unfold tilted
  rw [mul_pow,← pow_mul,show 2*(2*t) = 4*t by omega]
  refine le_trans (le_of_eq ?_) s
  rw [pow_add m]
  ring

theorem tilted_lower {r : ActualU1FiniteRegulator} {m : ℝ} (p : 0 < m) (b : m ≤ 1)
    (j : ℕ) : 1 + sizeAt r j ≤ m⁻¹ ^ j * (1 + tilted r m j) := by
  rw [tilted,mul_add,mul_one,← mul_assoc,← mul_pow,inv_mul_cancel₀ p.ne',one_pow,one_mul]
  exact add_le_add_right (one_le_pow₀ (one_le_inv₀ p |>.mpr b)) _

theorem unscale (r : ActualU1FiniteRegulator) {m : ℝ} (p : 0 < m) (b : m ≤ 1)
    (j : ℕ) : adjacent r j j ≤ m⁻¹ ^ ((j+1)*j+j) * score r m j := by
  have h : sizeAt r j = m⁻¹ ^ j * tilted r m j := by
    rw [tilted,← mul_assoc,← mul_pow,inv_mul_cancel₀ p.ne',one_pow,one_mul]
  have e := pow_le_pow_left₀ (add_nonneg zero_le_one (size_nn r (j+1))) (tilted_lower p b (j+1)) j
  refine (mul_le_mul e h.le (size_nn r j) (pow_nonneg
    (mul_nonneg (by positivity) (add_nonneg zero_le_one (tilted_nn _ p.le _))) _)).trans_eq ?_
  rw [score,mul_pow,pow_add m⁻¹ ((j+1)*j) j,pow_mul]
  ring

end FittedMoments

#print axioms FittedMoments.scaled_gain
#print axioms FittedMoments.tilted_lower
#print axioms FittedMoments.unscale
