import MovingPolar
import MovingCut

/-! A low-energy reading sees the entire input up to the original loss and the kinetic tail. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}

theorem miss_norm (he : 0 ≤ ε) (hh : 0 ≤ h)
    (hl : ∀ x, low U (h^2) x = x → (1-ε)*‖x‖^2 ≤ ‖normalized B x‖^2)
    (x : Fine n) :
    h * ‖invisible B x‖ ≤ h * Real.sqrt ε * ‖x‖ + ‖dirac U x‖ := by
  let a := low U (h^2) x
  have h1 : ‖a‖^2 ≤ ‖x‖^2 := by
    have d := low_distance U (h^2) x 1
    rw [Complex.ofReal_one,one_smul] at d
    change ‖a - x‖^2 = (1 - 2*1) * ‖a‖^2 + 1^2 * ‖x‖^2 at d
    linarith only [d,sq_nonneg ‖a-x‖]
  have h2 : ‖invisible B a‖ ≤ Real.sqrt ε * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt he]
    have la : (1-ε)*‖a‖^2 ≤ ‖normalized B a‖^2 := hl _ (low_twice _ _ _)
    linarith only [split_norm B a, la, mul_le_mul_of_nonneg_left h1 he]
  have h3 : h * ‖invisible B (x-a)‖ ≤ ‖dirac U x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    refine le_trans ?_ (high_distance U (h^2) x)
    exact mul_le_mul_of_nonneg_left (show ‖invisible B (x-a)‖^2 ≤ ‖x-a‖^2 by
      linarith only [split_norm B (x-a),sq_nonneg ‖normalized B (x-a)‖]) (sq_nonneg _)
  have eq : invisible B x = invisible B a + invisible B (x-a) := by
    rw [← map_add,add_sub_cancel]
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hh).trans ?_
  rw [mul_add,mul_assoc h]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 hh) h3

theorem seen_norm (he : 0 ≤ ε) (hh : 0 ≤ h)
    (hl : ∀ x, low U (h^2) x = x → (1-ε)*‖x‖^2 ≤ ‖normalized B x‖^2)
    (x : Fine n) (hq : ‖dirac U x‖^2 ≤ q * ‖x‖^2) :
    ((1-2*ε)*h^2 - 2*q)*‖x‖^2 ≤ h^2 * ‖normalized B x‖^2 := by
  have hu := pow_le_pow_left₀ (mul_nonneg hh (norm_nonneg _)) (miss_norm he hh hl x) 2
  have ht : (h*Real.sqrt ε*‖x‖ + ‖dirac U x‖)^2 ≤
      2 * (h*Real.sqrt ε*‖x‖)^2 + 2 * ‖dirac U x‖^2 := by
    linarith only [sq_nonneg (h*Real.sqrt ε*‖x‖ - ‖dirac U x‖)]
  have hs := hu.trans ht
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt he] at hs
  linarith only [hs,hq,congrArg (fun z : ℝ => h^2 * z) (split_norm B x)]

#print axioms PairObserver.miss_norm
#print axioms PairObserver.seen_norm

end PairObserver
end
