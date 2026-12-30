import SoftRank.Response
import SoftRank.Entropy

/-! Comparison with any smaller threshold, including zero when the mass is positive. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open Real
variable {s L : ℝ}

def width (m s t : ℝ) (p : ℕ) := log (1+t^(2*p)/(m^(2*p)+s^(2*p)))

theorem floor_lift (hm : 0 ≤ m) (hb : m ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (p : ℕ) (s : ℝ) : m^(2*p)+s^(2*p) ≤ lift m s p d := by
  rw [lift,pow_mul]
  exact add_le_add (pow_le_pow_left₀ (sq_nonneg _) (raised_floor hm hb hd) _) le_rfl

theorem extra_cost (m s t d : ℝ) (p : ℕ) :
    lift m t p d ≤ lift m s p d + t^(2*p) := by
  unfold lift
  have h : 0 ≤ s^(2*p) := by rw [pow_mul]; positivity
  linarith

theorem factor_bound (hm : 0 ≤ m) (hb : m ≤ 1) (ht : 0 < t)
    (hr : 0 < m^(2*p)+s^(2*p)) {d : ℝ} (hd : 0 ≤ d) :
    lift m t p d ≤ lift m s p d * exp (width m s t p) := by
  have hu := floor_lift hm hb hd p s
  rw [width,exp_log (by positivity),mul_add,mul_one]
  refine (extra_cost _ _ _ _ _).trans (add_le_add le_rfl ?_)
  exact le_trans (le_of_eq (mul_div_cancel₀ _ hr.ne').symm)
    (mul_le_mul_of_nonneg_right hu (by positivity))

theorem log_lifts (hm : 0 ≤ m) (hb : m ≤ 1) (ht : 0 < t)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < m^(2*p)+s^(2*p)) (U : Config n) :
    log (∏ i, lift m t p (energyEigen U i)) - log (∏ i, lift m s p (energyEigen U i)) ≤
      (width m s t p+1) * ∑ i, t^(2*p)/lift m t p (energyEigen U i) := by
  apply log_factors
  · exact fun i => hr.trans_le (floor_lift hm hb (energy_eigen_nonnegative U i) _ _)
  · intro i
    exact add_le_add le_rfl (pow_le_pow_left₀ hs hst _)
  · exact fun _ => extra_cost _ _ _ _ _
  · exact fun i => factor_bound hm hb ht hr (energy_eigen_nonnegative U i)

#print axioms SoftRank.width
#print axioms SoftRank.floor_lift
#print axioms SoftRank.extra_cost
#print axioms SoftRank.factor_bound
#print axioms SoftRank.log_lifts

end SoftRank
end
