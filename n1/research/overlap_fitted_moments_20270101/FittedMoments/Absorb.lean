import FittedMoments.Climb

/-! The comparison uses one higher odd order fixed from j and the mass exponent alone. No ratio of normalizing constants enters. -/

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

variable {r : ActualU1FiniteRegulator} {b j t : ℕ} {m x : ℝ}

theorem score_step (p : 0 < m) (a : 1 ≤ x)
    (g : x^(2*t) * tilted r m j ≤ tilted r m (j+2*t))
    (f : x^(2*t) * tilted r m (j+1) ≤ tilted r m (j+2*t+1)) :
    x^(2*t) * score r m j ≤ score r m (j+2*t) := by
  have u := zero_le_one.trans a
  have e := (le_mul_of_one_le_left (tilted_nn _ p.le _) (one_le_pow₀ a (n:=2*t))).trans f
  have d := pow_le_pow_left₀ (add_nonneg zero_le_one (tilted_nn _ p.le _)) (add_le_add_left e 1) j
  have q := d.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (tilted_nn _ p.le _))
    (show j ≤ j+2*t by omega))
  unfold score
  rw [mul_left_comm]
  exact mul_le_mul q g (mul_nonneg (pow_nonneg u _) (tilted_nn _ p.le _))
    (pow_nonneg (add_nonneg zero_le_one (tilted_nn _ p.le _)) _)

theorem absorb (p : 0 < m) (c : m ≤ 1) (a : 1 ≤ x)
    (v : m⁻¹ ≤ x^b) (w : b*((j+1)*j+j) ≤ 2*t)
    (g : x^(2*t) * tilted r m j ≤ tilted r m (j+2*t))
    (f : x^(2*t) * tilted r m (j+1) ≤ tilted r m (j+2*t+1)) :
    adjacent r j j ≤ score r m (j+2*t) := by
  have e := pow_le_pow_left₀ (inv_nonneg.mpr p.le) v ((j+1)*j+j)
  rw [← pow_mul] at e
  have q := e.trans (pow_le_pow_right₀ a w)
  exact (unscale r p c j).trans ((mul_le_mul_of_nonneg_right q
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (tilted_nn _ p.le _)) _) (tilted_nn _ p.le _))).trans
    (score_step p a g f))

end FittedMoments

#print axioms FittedMoments.score_step
#print axioms FittedMoments.absorb
