import SoftRank.Aperture
import XuGap.WardGramSlotSource

/-! Necessary budget for the exact profile and single-column source at fixed physical volume. -/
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
include hm hb hp hR ht hd hv hk hc

theorem necessary (ha : 0 < t) (hr : 0 < r) (hD : 0 ≤ D)
    (h : PowerProfile β m p t r n D) :
    R^k * c ≤ Real.exp (r*D/2) := by
  have e := sharp_cost β m p t r hp ha hr hD h
  have hz := pos_of_mul_pos_right ((comparison_pos _ _ _ ha).trans_le e)
    (Real.exp_pos _).le
  exact le_of_mul_le_mul_right ((probability_lower hm hb hp hR ht hd hv hk hc).trans e) hz

theorem no_profile (ha : 0 < t) (hr : 0 < r) (hD : 0 ≤ D)
    (hf : Real.exp (r*D/2) < R^k * c) : ¬ PowerProfile β m p t r n D :=
  fun h => not_lt_of_ge (necessary hm hb hp hR ht hd hv hk hc ha hr hD h) hf

omit hp hc in
theorem no_slot (ha : 0 < t) (hr : 0 < r) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (cells : ℕ) (hside : ((n:ℝ)*t)^4 ≤ L*cells)
    (hvac : c * comparison β m 4 0 n ≤ ∫ U in V, density β m 4 0 U ∂linkMeasure n)
    (hf : Real.exp (r*(96*D*L*cells)/2) < R^k * c) : ¬ SlotSource β m t r n D :=
  fun h => no_profile hm hb (by decide : 0 < 4) hR ht hd hv hk hvac ha hr
    (by positivity) hf (slot_profile β m t r ha hD cells hside h)

#print axioms SoftRank.necessary
#print axioms SoftRank.no_profile
#print axioms SoftRank.no_slot

end SoftRank
end
