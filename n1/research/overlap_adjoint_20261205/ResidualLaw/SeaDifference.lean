import ResidualLaw.SeaParametric

/-! The subtraction is made in the undivided integral. The vacuum
in the subtraction is always that at the moving mass. The only
massless ratio used is the original gauge-integrated functional. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n

variable (q : ActualU1FiniteSourceRequest r)
    {k : ℕ} (f : ℝ → r.gaugeConfig → Fin k → r.slots → ℂ)

theorem sea_integrable_rows (hf : SeaRepresentative r f) (t : ℝ) :
    Integrable (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
      fieldWord U t k (f t U)) μ := by
  letI : IsFiniteMeasure μ := by unfold linkMeasure; infer_instance
  exact ((sea_weighted_joint r f hf).comp (continuous_const.prodMk
    (continuous_id (X := r.gaugeConfig)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def sea_subtraction (t : ℝ) (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * (fieldWord U t k (f t U) -
    actualU1SourceFunctional r q * vacuum U t)

theorem sea_centered (hf : SeaRepresentative r f) (t : ℝ) :
    (∫ U, sea_subtraction r q f t U ∂μ) =
      numerator r.beta t k (f t) - actualU1SourceFunctional r q * Z t := by
  have h (U : r.gaugeConfig) : sea_subtraction r q f t U =
      (gaugeDensity r.beta U : ℂ) * fieldWord U t k (f t U) -
      actualU1SourceFunctional r q * ((gaugeDensity r.beta U : ℂ) * vacuum U t) := by
    rw [sea_subtraction,mul_sub,mul_left_comm (gaugeDensity r.beta U : ℂ)
      (actualU1SourceFunctional r q)]
  simp_rw [h]
  rw [integral_sub (sea_integrable_rows r f hf t)
    ((sea_integrable r t).const_mul _),integral_const_mul]
  rfl

theorem sea_difference (hf : SeaRepresentative r f) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    expectation r.beta t k (f t) - actualU1SourceFunctional r q =
      (∫ U, sea_subtraction r q f t U ∂μ) / Z t := by
  rw [sea_centered r q f hf,sub_div,mul_div_cancel_right₀ _ (sea_nonzero r ht ht1)]
  rfl

theorem sea_difference_le (hf : SeaRepresentative r f) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ε : ℝ) :
    ‖expectation r.beta t k (f t) - actualU1SourceFunctional r q‖ ≤ ε ↔
      ‖∫ U, sea_subtraction r q f t U ∂μ‖ ≤ ε * (Z t).re := by
  obtain ⟨a,b⟩ := sea_lower r ht ht1
  rw [sea_difference r q f hf ht ht1,norm_div,sea_abs r ht ht1,
    div_le_iff₀ (a.trans_le b)]

theorem sea_variation_le (hf : SeaRepresentative r f) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (budget : (∫ U, ‖sea_subtraction r q f t U‖ ∂μ) ≤
      ε * (actualU1VacuumDenominator r).re) :
    ‖expectation r.beta t k (f t) - actualU1SourceFunctional r q‖ ≤ ε := by
  rw [sea_difference_le r q f hf ht ht1]
  exact (norm_integral_le_integral_norm _).trans (budget.trans
    (mul_le_mul_of_nonneg_left (sea_lower r ht ht1).2 he))

#print axioms XuGap.sea_integrable_rows
#print axioms XuGap.sea_subtraction
#print axioms XuGap.sea_centered
#print axioms XuGap.sea_difference
#print axioms XuGap.sea_difference_le
#print axioms XuGap.sea_variation_le
end XuGap
