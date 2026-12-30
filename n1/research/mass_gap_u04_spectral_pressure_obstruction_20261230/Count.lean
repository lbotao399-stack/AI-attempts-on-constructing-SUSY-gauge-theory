import SoftRank.Pressure
import SoftRank.Reference
import XuGap.WardGramRank

/-! The true weighted trace and a pointwise bound for the increment in log pressure. -/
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
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}

theorem native_count (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    (hb : m ≤ 1) (p : ℕ) (ht : 0 < t) :
    XuGap.WardGram.count (kernel U m) p t =
      ∑ i, t^(2*p) / lift m t p (energyEigen U i) := by
  rw [count_trace _ _ _ ht,as_ordered,ordered_inv _ _ (resolvent_right ha hm hb ht p),
    order_trace,resolvent_trace,mul_sum]
  simp only [div_eq_mul_inv]

def loss (m s t : ℝ) (p : ℕ) := (width m s t p + 1) / ((4*p:ℕ) : ℝ)

theorem loss_pos (hp : 0 < p) (hr : 0 < m^(2*p)+s^(2*p)) (ht : 0 < t) :
    0 < loss m s t p := by
  have e : 1 ≤ 1 + t^(2*p)/(m^(2*p)+s^(2*p)) :=
    le_add_of_nonneg_right (by positivity)
  have hw : 0 ≤ width m s t p := Real.log_nonneg e
  unfold loss
  positivity

theorem log_pressure (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    (hb : m ≤ 1) (hp : 0 < p) (ht : 0 < t)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < m^(2*p)+s^(2*p)) :
    Real.log (pressure (kernel U m) p t) - Real.log (pressure (kernel U m) p s) ≤
      loss m s t p * XuGap.WardGram.count (kernel U m) p t := by
  have h := log_lifts hm hb ht hs hst hr U
  rw [← native_product ha hm hb hp,← native_product ha hm hb hp, ← native_count ha hm hb p ht,
    Real.log_pow,Real.log_pow,← mul_sub] at h
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact h

theorem earlier_pos (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (hb : m ≤ 1)
    (hp : 0 < p) (hr : 0 < m^(2*p)+s^(2*p)) : 0 < pressure (kernel U m) p s := by
  have h : 0 < pressure (kernel U m) p s ^ (4*p) := by
    rw [native_product ha hm hb hp]
    exact prod_pos fun i _ => hr.trans_le (floor_lift hm hb (energy_eigen_nonnegative U i) _ _)
  exact lt_of_le_of_ne (pressure_nonneg _ _ _) fun h' =>
    h.ne' (by rw [← h',zero_pow (by positivity : 4*p ≠ 0)])

#print axioms SoftRank.native_count
#print axioms SoftRank.loss
#print axioms SoftRank.loss_pos
#print axioms SoftRank.log_pressure
#print axioms SoftRank.earlier_pos

end SoftRank
end
