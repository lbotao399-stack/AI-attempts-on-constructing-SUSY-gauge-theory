import ResidualLaw.SeaBorel

/-! The physical one-line reading as an integrable nonnegative
density, with the normalization of the positive-mass vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n
variable {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

theorem sea_weight_borel (t : ℝ) : Measurable (sea_weight r t) :=
  (mass_weight_continuous r t).measurable.div_const _

theorem sea_pair_borel (t : ℝ) (l : r.gaugeConfig → Line r.geometry.n)
    (hl : Measurable fun U => (l U).row) :
    Measurable (sea_pair_weight r t l) := by
  have a := sea_borel_power r (sea_vec_borel r hl (sea_K_borel r t))
  have e : sea_pair_weight r t l =
      fun U => sea_weight r t U * (t * rowPower ((l U).row ᵥ* sea_K_extension r t U)) := by
    funext U
    by_cases h : gaugeDensity r.beta U = 0
    · simp [sea_pair_weight,sea_weight_zero r t U h]
    · rw [sea_pair_weight,sea_K_active r t U h]
  rw [e]
  exact (sea_weight_borel r t).mul (measurable_const.mul a)

include hm hm1 in
theorem sea_pair_bound (l : r.gaugeConfig → Line r.geometry.n) (U : r.gaugeConfig)
    {F : ℝ} (hl : gaugeDensity r.beta U ≠ 0 → rowLength (l U).row ≤ F) :
    sea_pair_weight r m l U ≤ sea_weight r m U * (F^2 / m) := by
  by_cases h : gaugeDensity r.beta U = 0
  · simp [sea_pair_weight,sea_weight_zero r m U h]
  apply mul_le_mul_of_nonneg_left _ (sea_weight_nonnegative r hm hm1 U)
  have e := (sea_row_bound r.beta U h hm hm1 (l U).row).trans (div_le_div_of_nonneg_right (hl h) hm.le)
  rw [← rowLength_sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rowLength_nn _) e 2) hm.le).trans_eq ?_
  field_simp
  ring

include hm hm1 in
theorem sea_pair_integrable (l : r.gaugeConfig → Line r.geometry.n)
    (hl : Measurable fun U => (l U).row)
    {F : ℝ} (bound : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (l U).row ≤ F) :
    Integrable (sea_pair_weight r m l) μ := by
  refine ((sea_weight_integrable r m).mul_const (F^2/m)).mono'
    (sea_pair_borel r m l hl).aestronglyMeasurable (ae_of_all _ ?_)
  intro U
  rw [Real.norm_of_nonneg (sea_pair_nonnegative r hm hm1 l U)]
  exact sea_pair_bound r hm hm1 l U (bound U)

include hm hm1 in
theorem sea_line_integral (l : r.gaugeConfig → Line r.geometry.n)
    (hl : Measurable fun U => (l U).row)
    {F : ℝ} (bound : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (l U).row ≤ F)
    (S : Set r.gaugeConfig) :
    (((1-m) * ∫ U in S, sea_pair_weight r m l U ∂μ : ℝ):ℂ) =
      (∫ U in S, (gaugeDensity r.beta U : ℂ) * fieldKet U m ((l U).put 1) ∂μ) / Z m ∧
    IntegrableOn (fun U => (gaugeDensity r.beta U : ℂ) * fieldKet U m ((l U).put 1)) S μ := by
  have a : Integrable (fun U => (((1-m) * sea_pair_weight r m l U : ℝ):ℂ)) μ := ((sea_pair_integrable r hm hm1 l hl bound).const_mul (1-m)).ofReal
  constructor
  · rw [← integral_const_mul,← integral_complex_ofReal,← integral_div]
    exact integral_congr_ae (ae_of_all _ (sea_pair_physical r hm hm1 l))
  · refine (a.mul_const (Z m)).integrableOn.congr (ae_of_all _ ?_)
    intro U
    change (((1-m) * sea_pair_weight r m l U : ℝ):ℂ) * Z m = _
    rw [sea_pair_physical r hm hm1,div_mul_cancel₀ _ (sea_nonzero r hm.le hm1)]

#print axioms XuGap.sea_weight_borel
#print axioms XuGap.sea_pair_borel
#print axioms XuGap.sea_pair_bound
#print axioms XuGap.sea_pair_integrable
#print axioms XuGap.sea_line_integral
end XuGap
