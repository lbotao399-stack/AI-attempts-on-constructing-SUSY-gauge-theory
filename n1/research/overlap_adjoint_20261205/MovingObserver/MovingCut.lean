import ObserverSpectrum

/-! Closed upper spectral cut on the original overlap. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

variable {n : ℕ} [NeZero n] (U : Config n) (μ : ℝ)

def low := regular (basis U) (fun i => -energy U i) (-μ)

theorem low_coord (v : Fine n) (i : Slot n) :
    (basis U).repr (low U μ v) i =
      if energy U i ≤ μ then (basis U).repr v i else 0 := by
  simp only [low, regular_coord, neg_le_neg_iff]

theorem low_twice (v : Fine n) : low U μ (low U μ v) = low U μ v :=
  regular_idem _ _ _ v

theorem low_distance (v : Fine n) (r : ℝ) :
    ‖low U μ v - (r : ℂ) • v‖^2 =
      (1-2*r) * ‖low U μ v‖^2 + r^2 * ‖v‖^2 := by
  rw [← parseval (basis U), ← parseval (basis U) (low U μ v), ← parseval (basis U) v,
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, low_coord]
  split
  · rw [← one_smul ℂ ((basis U).repr v i), smul_smul, mul_one, ← sub_smul, norm_smul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Complex.ofReal_one, one_smul]
    ring
  · rw [zero_sub, norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    simp

theorem low_energy (v : Fine n) :
    ‖dirac U (low U μ v)‖^2 ≤ μ * ‖low U μ v‖^2 := by
  rw [kinetic_sum (basis U) (energy U) _ (native_eigen U),← parseval (basis U),mul_sum]
  apply sum_le_sum
  intro i _
  rw [low_coord]
  split
  · exact mul_le_mul_of_nonneg_right (by assumption) (sq_nonneg _)
  · simp

theorem high_energy (v : Fine n) :
    μ * (‖v‖^2 - ‖low U μ v‖^2) ≤ ‖dirac U v‖^2 := by
  rw [kinetic_sum (basis U) (energy U) _ (native_eigen U),← parseval (basis U) v,
    ← parseval (basis U), ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [low_coord]
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg (XuGap.ActualD01SpectralProjection.energy_eigen_nonnegative U i)
      (sq_nonneg _)
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge ‹_›) (sq_nonneg _)

theorem high_distance (v : Fine n) :
    μ * ‖v - low U μ v‖^2 ≤ ‖dirac U v‖^2 := by
  have he := low_distance U μ v 1
  rw [Complex.ofReal_one, one_smul, norm_sub_rev] at he
  rw [he, show (1 - 2*(1:ℝ))*‖low U μ v‖^2 + 1^2*‖v‖^2 = ‖v‖^2-‖low U μ v‖^2 by ring]
  exact high_energy U μ v

#print axioms XuGap.MovingObserver.low_coord
#print axioms XuGap.MovingObserver.low_twice
#print axioms XuGap.MovingObserver.low_distance
#print axioms XuGap.MovingObserver.low_energy
#print axioms XuGap.MovingObserver.high_energy
#print axioms XuGap.MovingObserver.high_distance

end XuGap.MovingObserver
