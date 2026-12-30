import SoftRank.Count
import SoftRank.Tangent
import XuGap.WardGramMoment
import XuGap.WardGramPositive

/-! First moment on the determinant-weighted law itself, including zero modes. -/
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
variable (hm : 0 ≤ m) (hb : m ≤ 1) (hp : 0 < p) (ht : 0 < t)
  (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < m^(2*p)+s^(2*p))
include hm hb hp ht hs hst hr

theorem weighted_line (β D : ℝ) (U : Config n) :
    (1+loss m s t p*D)*density β m p t U ≤
      loss m s t p*measuredCount β m p t U +
      Real.exp (loss m s t p*D)*density β m p s U := by
  by_cases ha : gaugeDensity β U = 0
  · simp [measuredCount,density,ha]
  have h := supporting_line (pressure_pos _ p ht) (earlier_pos ha hm hb hp hr)
    (log_pressure ha hm hb hp ht hs hst hr) D
  have e := mul_le_mul_of_nonneg_left h (density_nonneg β U)
  simp only [measuredCount,density]
  linarith

theorem weighted_moment (β D : ℝ) :
    (1+loss m s t p*D)*comparison β m p t n ≤
      loss m s t p*moment β m p t n +
      Real.exp (loss m s t p*D)*comparison β m p s n := by
  have h₁ := (density_integrable (n:=n) β m p t).const_mul (1+loss m s t p*D)
  have h₂ := (measured_integrable (n:=n) β m p t ht).const_mul (loss m s t p)
  have h₃ := (density_integrable (n:=n) β m p s).const_mul (Real.exp (loss m s t p*D))
  have e := integral_mono h₁ (h₂.add h₃)
    (fun U => weighted_line hm hb hp ht hs hst hr β D U)
  simp only [Pi.add_apply] at e
  rwa [integral_add h₂ h₃,integral_const_mul,integral_const_mul,integral_const_mul] at e

theorem tilted_count (h : Real.exp (loss m s t p * D) * comparison β m p s n ≤
      comparison β m p t n) : D * comparison β m p t n ≤ moment β m p t n :=
  remove_slope (loss_pos hp hr ht) (weighted_moment hm hb hp ht hs hst hr β D) h

#print axioms SoftRank.weighted_line
#print axioms SoftRank.weighted_moment
#print axioms SoftRank.tilted_count

end SoftRank
end
