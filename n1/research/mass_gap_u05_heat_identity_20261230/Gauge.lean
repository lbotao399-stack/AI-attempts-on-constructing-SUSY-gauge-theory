import ThermalWords.GoodCoefficients
import XuGap.ActualU2GaugeMass
import XuGap.ActualU1GaugeContinuityU01

/-! A comparison of two unnormalized gauge integrals. All estimates are restricted to the exact support. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}

def gaugeMass (n : ℕ) [NeZero n] (β : ℝ) := ∫ U, gaugeDensity β U ∂linkMeasure n

def linkRead (β : ℝ) (f : Config n → ℂ) :=
  ∫ U, (gaugeDensity β U:ℂ) * f U ∂linkMeasure n

def SummableLinks (β : ℝ) (f : Config n → ℂ) :=
  Integrable (fun U => (gaugeDensity β U:ℂ) * f U) (linkMeasure n)

theorem mass_nonneg (n : ℕ) [NeZero n] (β : ℝ) : 0 ≤ gaugeMass n β :=
  integral_nonneg (gauge_density_nonnegative β)

theorem summable_links {f : Config n → ℂ} (h : Continuous f) : SummableLinks β f := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem link_bound {f : Config n → ℂ} (p : ∀ U, gaugeDensity β U ≠ 0 → ‖f U‖ ≤ B) :
    ‖linkRead β f‖ ≤ gaugeMass n β * B := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have i : Integrable (fun U => gaugeDensity β U * B) (linkMeasure n) :=
    ((gaugeDensity_continuous β).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold linkRead gaugeMass
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le i
  apply Eventually.of_forall
  intro U
  by_cases h : gaugeDensity β U = 0
  · simp [h]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gauge_density_nonnegative β U)]
  exact mul_le_mul_of_nonneg_left (p U h) (gauge_density_nonnegative β U)

theorem link_error {f g : Config n → ℂ} (i : SummableLinks β f) (j : SummableLinks β g)
    (p : ∀ U, gaugeDensity β U ≠ 0 → ‖f U - g U‖ ≤ B) :
    ‖linkRead β f - linkRead β g‖ ≤ gaugeMass n β * B := by
  unfold linkRead
  rw [← integral_sub i j]
  simpa only [linkRead,mul_sub] using link_bound (f:=fun U => f U - g U) p

#print axioms ThermalWords.gaugeMass
#print axioms ThermalWords.linkRead
#print axioms ThermalWords.SummableLinks
#print axioms ThermalWords.mass_nonneg
#print axioms ThermalWords.summable_links
#print axioms ThermalWords.link_bound
#print axioms ThermalWords.link_error

end ThermalWords
end
