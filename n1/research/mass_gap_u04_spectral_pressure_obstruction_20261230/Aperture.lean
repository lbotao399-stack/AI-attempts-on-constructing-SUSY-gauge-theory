import SoftRank.Pressure
import XuGap.WardGramWeight

/-! A lower comparison on the very same ordered Haar law, restricted only on the right. -/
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

def included (U : Config n) (keep : ℝ → Bool) (k : ℕ) : Prop :=
  2*k ≤ (energyMask U keep).rank

theorem rank_density (hm : 0 ≤ m) (hb : m ≤ 1)
    (hp : 0 < p) (hr : 1 ≤ R) (ht : R^2 * (m^2+b^2) ≤ t^2)
    (hc : ∀ d, keep d → d ≤ b^2) (hk : gaugeDensity β U ≠ 0 → included U keep k) :
    R^k * density β m p 0 U ≤ density β m p t U := by
  by_cases he : gaugeDensity β U = 0
  · simp [density,he]
  rw [density,density,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (rank_pressure he hm hb hp hr ht (hk he) hc)
    (density_nonneg _ _)

theorem total_lower (hm : 0 ≤ m) (hb : m ≤ 1) (hp : 0 < p)
    (hr : 1 ≤ R) (ht : R^2 * (m^2+b^2) ≤ t^2) (hc : ∀ d, keep d → d ≤ b^2)
    (hv : MeasurableSet V)
    (hk : ∀ U ∈ V, gaugeDensity β U ≠ 0 → included U keep k) :
    R^k * (∫ U in V, density β m p 0 U ∂linkMeasure n) ≤ comparison β m p t n := by
  rw [← integral_indicator hv,← integral_const_mul,comparison]
  apply integral_mono (((density_integrable _ _ _ _).indicator hv).const_mul _)
    (density_integrable _ _ _ _)
  intro U
  dsimp only
  by_cases h : U ∈ V
  · rw [Set.indicator_of_mem h]
    exact rank_density hm hb hp hr ht hc (hk U h)
  rw [Set.indicator_of_not_mem h,mul_zero]
  exact density_nn _ _ _ _ _

theorem probability_lower (hm : 0 ≤ m) (hb : m ≤ 1) (hp : 0 < p)
    (hr : 1 ≤ R) (ht : R^2 * (m^2+b^2) ≤ t^2) (hc : ∀ d, keep d → d ≤ b^2)
    (hv : MeasurableSet V)
    (hk : ∀ U ∈ V, gaugeDensity β U ≠ 0 → included U keep k)
    (hc' : c * comparison β m p 0 n ≤ ∫ U in V, density β m p 0 U ∂linkMeasure n) :
    (R^k * c) * comparison β m p 0 n ≤ comparison β m p t n := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc' (pow_nonneg (zero_le_one.trans hr) _)).trans
    (total_lower hm hb hp hr ht hc hv hk)

#print axioms SoftRank.included
#print axioms SoftRank.rank_density
#print axioms SoftRank.total_lower
#print axioms SoftRank.probability_lower

end SoftRank
end
