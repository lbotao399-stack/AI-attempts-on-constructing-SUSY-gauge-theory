import SeaRows.Semicontinuous
import SeaRows.Energy

/-! The two rows depend on the same history. Absolute height sums and the positive row price are integrable for every continuous pair of rows. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

open MeasureTheory
abbrev Family (s : ActualU1ResidualStage) := Field s → Row s.reference.geometry.n
abbrev links (s : ActualU1ResidualStage) := linkMeasure s.reference.geometry.n

def bracket (s : ActualU1ResidualStage) (p : Field s → ℝ) : ℝ :=
  (∫ U, sea s U * p U ∂links s) / s.Z.re

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

theorem compact_integral {p : Field s → ℝ} (hp : Continuous p) :
    Integrable (fun V => sea s V * p V) (links s) := by
  letI : IsProbabilityMeasure (links s) := by unfold links linkMeasure; infer_instance
  exact ((sea_continuous s).mul hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hs in
theorem priced_integral {p B : Field s → ℝ}
    (hp : ∀ U, Active s.reference.beta U s.mass → 0 ≤ p U)
    (hc : ∀ U, Active s.reference.beta U s.mass → LowerSemicontinuousAt p U)
    (hb : ∀ U, Active s.reference.beta U s.mass → p U ≤ B U) (hB : Continuous B) :
    Integrable (fun U => sea s U * p U) (links s) := by
  apply (compact_integral hB).mono' (sea_lsc s hs hp hc).measurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro U
  by_cases h0 : sea s U = 0
  · rw [h0,zero_mul,zero_mul,norm_zero]
  have hu := sea_active s hs h0
  rw [Real.norm_of_nonneg (mul_nonneg (sea_nonneg s hs U) (hp U hu))]
  exact mul_le_mul_of_nonneg_left (hb U hu) (sea_nonneg s hs U)

include hs in
theorem variation_integrable {A : Field s → Op s.reference.geometry.n}
    (ha : ∀ U, Active s.reference.beta U s.mass → ContinuousAt A U)
    (hc : ∀ U, Active s.reference.beta U s.mass → Commute (inverseEnergy U) (A U))
    (hb : ∀ U, Active s.reference.beta U s.mass → BlockBound U s.mass (A U))
    {f g : Family s} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun U => sea s U * variation U (A U) (f U) (g U)) (links s) := by
  apply priced_integral hs (B:=fun U => ‖col (f U)‖ * ‖col (g U)‖ / s.mass)
    (fun _ _ => variation_nonneg _ _ _ _)
  · exact fun U h => variation_at h (ha U h) hf.continuousAt hg.continuousAt
  · exact fun U h => unweighted_sum h (hc U h) (hb U h) _ _
  exact ((col_continuous.comp hf).norm.mul (col_continuous.comp hg).norm).div_const _

include hs in
theorem power_integrable {f : Family s} (hf : Continuous f) :
    Integrable (fun U => sea s U * power U s.mass (f U)) (links s) := by
  apply priced_integral hs (B:=fun U => ‖col (f U)‖^2 / s.mass)
    (fun _ h => power_nonneg h _)
  · exact fun _ h => (power_at h hf.continuousAt).lowerSemicontinuousAt
  · exact fun _ h => power_bound h _
  exact ((col_continuous.comp hf).norm.pow _).div_const _

theorem mass_integrable {g : Family s} (hg : Continuous g) :
    Integrable (fun U => sea s U * ‖col (g U)‖^2) (links s) :=
  compact_integral ((col_continuous.comp hg).norm.pow 2)

#print axioms XuGap.SeaRows.Family
#print axioms XuGap.SeaRows.links
#print axioms XuGap.SeaRows.bracket
#print axioms XuGap.SeaRows.compact_integral
#print axioms XuGap.SeaRows.priced_integral
#print axioms XuGap.SeaRows.variation_integrable
#print axioms XuGap.SeaRows.power_integrable
#print axioms XuGap.SeaRows.mass_integrable

end XuGap.SeaRows
