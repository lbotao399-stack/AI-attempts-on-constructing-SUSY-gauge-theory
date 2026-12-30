import SoftRank.Tilt
import SoftRank.Tiny
import SoftRank.Profile
import SoftRank.Vacuum

/-! An endpoint count forced by a single event on the vacuum law, including the massless test. -/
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
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
variable (hm : 0 ≤ m) (hb : m ≤ 1) (hp : 0 < p)
  (hR : 1 ≤ R) (ht : R^2 * (m^2+b^2) ≤ t^2) (hd : ∀ d, keep d → d ≤ b^2)
  (hv : MeasurableSet V) (hk : ∀ U ∈ V, gaugeDensity β U ≠ 0 → included U keep k)
  (hc : c * comparison β m p 0 n ≤ ∫ U in V, density β m p 0 U ∂linkMeasure n)
variable (ha : 0 < t)

theorem zero_pressure_test {ε : ℝ} (he : 0 < ε) (hp : 0 < p) (hR : 1 ≤ R)
    (ht : R^2*b^2 ≤ t^2) (hd : ∀ d, keep d → d ≤ b^2)
    (hv : MeasurableSet V) (hk : ∀ U ∈ V, gaugeDensity β U ≠ 0 → included U keep k)
    (hc : ∀ m, 0 < m → m ≤ ε →
      c * comparison β m p 0 n ≤ ∫ U in V, density β m p 0 U ∂linkMeasure n) :
    (R^k * c) * comparison β 0 p 0 n ≤ comparison β 0 p t n := by
  exact probability_lower le_rfl zero_le_one hp hR (by simpa using ht : R^2*(0^2+b^2) ≤ t^2)
    hd hv hk (massless_event ε he hc)

include hm hb hp hR ht hd hv hk hc ha in
theorem endpoint_count (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : 0 < m^(2*p)+s^(2*p))
    (href : comparison β m p s n ≤ L * comparison β m p 0 n)
    (g : Real.exp (loss m s t p * D) * L ≤ R^k * c) :
    D * comparison β m p t n ≤ moment β m p t n := by
  apply tilted_count hm hb hp ha hs hst hr
  refine (mul_le_mul_of_nonneg_left href (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right g (comparison_nonneg _ _ _ _)).trans
    (probability_lower hm hb hp hR ht hd hv hk hc)

include hp hd hk hv ha hR in
theorem zero_count {ε : ℝ} (he : 0 < ε)
    (h : R^2*b^2 ≤ t^2) (hs : 0 < s) (hst : s ≤ t)
    (hvac : ∀ m, 0 < m → m ≤ ε →
      c * comparison β m p 0 n ≤ ∫ U in V, density β m p 0 U ∂linkMeasure n)
    (hc' : chargeCost n s * comparison β (testMass 0 s) p 0 n ≤ L * comparison β 0 p 0 n)
    (g : Real.exp (loss 0 s t p * D) * L ≤ R^k * c) :
    D * comparison β 0 p t n ≤ moment β 0 p t n := by
  exact endpoint_count le_rfl zero_le_one hp hR (by simpa using h : R^2*(0^2+b^2) ≤ t^2)
    hd hv hk (massless_event ε he hvac) ha hs.le hst (by positivity)
    ((tiny_partition β s hp).trans hc') g

#print axioms SoftRank.zero_pressure_test
#print axioms SoftRank.endpoint_count
#print axioms SoftRank.zero_count

end SoftRank
end
