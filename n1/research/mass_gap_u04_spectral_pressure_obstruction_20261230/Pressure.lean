import SoftRank.Order
import SoftRank.Response
import XuGap.WardGramPressure

/-! The exact determinant ratio lower bound for the ordered U01 matrix. -/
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

theorem as_ordered (U : Config n) (m t : ℝ) (p : ℕ) :
    smooth (kernel U m) p t = orderedMatrix (filtered U m t p) := by
  rw [smooth,massive_order,order_power,← order_identity (n:=n)]
  rfl

theorem native_product (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    (hb : m ≤ 1) (hp : 0 < p) (t : ℝ) :
    pressure (kernel U m) p t ^ (4*p) = ∏ i, lift m t p (energyEigen U i) := by
  rw [pressure,Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity),
    as_ordered,order_det,lift_volume ha hm hb]

theorem rank_pressure (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    (hb : m ≤ 1) (hp : 0 < p) (hr : 1 ≤ R)
    (ht : R^2 * (m^2+b^2) ≤ t^2) (hk : 2*k ≤ (energyMask U keep).rank)
    (hc : ∀ d, keep d → d ≤ b^2) :
    R^k * pressure (kernel U m) p 0 ≤ pressure (kernel U m) p t := by
  apply le_of_pow_le_pow_left₀ (show 4*p ≠ 0 by positivity) (pressure_nonneg _ _ _)
  rw [mul_pow,native_product ha hm hb hp,native_product ha hm hb hp]
  exact mask_prod hm hb hp hr ht hk hc

#print axioms SoftRank.as_ordered
#print axioms SoftRank.native_product
#print axioms SoftRank.rank_pressure

end SoftRank
end
