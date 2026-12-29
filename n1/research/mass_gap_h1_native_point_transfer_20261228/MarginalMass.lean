import D4Bridge.MarginalPair

/-! The normalized marginal carries the original squared mass and a single vacuum denominator. No probability density relative to the vacuum on individual configurations is required. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {b : Micro S}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {f g : MagCoord → ℝ}

def normalizedEndpoint (b : Micro S) (f h : MagCoord → ℝ) (U : Config b.side) : ℝ :=
  (b.mass^2 / b.vac.integral) * endpointDensity b f h U

theorem normalized_endpoint_integrable (b : Micro S) (f h : MagCoord → ℝ) :
    Integrable (normalizedEndpoint b f h) (linkMeasure b.side) :=
  (endpoint_integrable b f h).const_mul _

theorem ordered_endpoint (e : Even b.side) (u : Continuous f) (v : Continuous g) :
    (normalizedMass b f g).re =
      ∫ U, normalizedEndpoint b f g U ∂linkMeasure b.side := by
  unfold normalizedEndpoint
  rw [endpoint_normalization e u v, integral_const_mul]
  ring

def commonWeight (b : Micro S) (f g : MagCoord → ℝ) : ℝ :=
  sharedIntegral (linkMeasure b.side) (normalizedEndpoint b f (f+g))
    (normalizedEndpoint b g (f+g))

theorem common_weight_bounds (e : Even b.side) (u : Continuous f) (v : Continuous g)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (normalizedMass b f g).re ≤ commonWeight b f g ∧
    commonWeight b f g ≤ 2 * (normalizedMass b f g).re := by
  rw [ordered_endpoint e u v]
  refine shared_density_bounds (normalized_endpoint_integrable b f (f+g))
    (normalized_endpoint_integrable b g (f+g)) (normalized_endpoint_integrable b f g) ?_
  intro U
  obtain ⟨a,d,_⟩ := endpoint_bounds b hf hg U
  let c := b.mass^2 / b.vac.integral
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (vac_nonneg _)
  have t (x y : ℝ) : min (c*x) (c*y) = c*min x y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hc)]
    rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hc)]
  unfold normalizedEndpoint
  rw [t, mul_left_comm 2 c]
  exact ⟨mul_le_mul_of_nonneg_left a hc,mul_le_mul_of_nonneg_left d hc⟩

#print axioms XuGap.NativeSchwartz.normalizedEndpoint
#print axioms XuGap.NativeSchwartz.normalized_endpoint_integrable
#print axioms XuGap.NativeSchwartz.ordered_endpoint
#print axioms XuGap.NativeSchwartz.commonWeight
#print axioms XuGap.NativeSchwartz.common_weight_bounds
end XuGap.NativeSchwartz
