import ResidualLaw.SeaPairIntegral

/-! Sum the absolute spectral contributions first. Both positive
factors in the integral may be restricted to the same event.
The choice of both tests may depend on the entire configuration. -/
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

variable (l : r.gaugeConfig → Line r.geometry.n) (y : SourceRow r)
    (hl : Measurable fun U => (l U).row) (hy : Measurable y)
    {F Y : ℝ} (bound : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (l U).row ≤ F)
    (yp : 0 ≤ Y) (cost : ∀ U, gaugeDensity r.beta U ≠ 0 → rowLength (y U) ≤ Y)

include hm hm1 cost in
theorem sea_geometric_dom (U : r.gaugeConfig) :
    sea_weight r m U * sea_total r m (fun V => (l V).row) y U ≤
      Y * Real.sqrt (sea_weight r m U * (sea_pair_weight r m l U / m)) := by
  rw [sea_geometric r hm hm1,mul_left_comm Y,mul_comm Y]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [sea_weight_zero r m U h]
  refine mul_le_mul_of_nonneg_left ?_ (sea_weight_nonnegative r hm hm1 U)
  exact (sea_variation r.beta U h hm hm1 _ _ _).trans
    (mul_le_mul_of_nonneg_left (cost U h) (rowLength_nn _))

include hm hm1 hl hy bound yp cost in
theorem sea_integrated_event (S : Set r.gaugeConfig) :
    IntegrableOn (fun U => sea_weight r m U * sea_total r m (fun V => (l V).row) y U) S μ ∧
    (∫ U in S, sea_weight r m U * sea_total r m (fun V => (l V).row) y U ∂μ) ≤
      Y * Real.sqrt ((∫ U in S, sea_weight r m U ∂μ) *
        ((∫ U in S, sea_pair_weight r m l U ∂μ) / m)) := by
  have a := sea_weight_nonnegative r hm hm1
  have b : ∀ U, 0 ≤ sea_pair_weight r m l U / m :=
    fun U => div_nonneg (sea_pair_nonnegative r hm hm1 l U) hm.le
  have ha : IntegrableOn (sea_weight r m) S μ := (sea_weight_integrable r m).integrableOn
  have hb : IntegrableOn (fun U => sea_pair_weight r m l U / m) S μ :=
    ((sea_pair_integrable r hm hm1 l hl bound).div_const _).integrableOn
  have hg := geometric_integrable a b ha hb
  have dom := sea_geometric_dom r hm hm1 l y cost
  have hint : IntegrableOn (fun U =>
      sea_weight r m U * sea_total r m (fun V => (l V).row) y U) S μ := by
    refine (hg.const_mul Y).mono' ((sea_weight_borel r m).mul
      (sea_total_borel r m hl hy)).aestronglyMeasurable (ae_of_all _ ?_)
    intro U
    have hn : 0 ≤ sea_total r m (fun V => (l V).row) y U := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (a U) hn)]
    exact dom U
  refine ⟨hint,(integral_mono hint (hg.const_mul Y) dom).trans ?_⟩
  rw [integral_const_mul,← integral_div]
  exact mul_le_mul_of_nonneg_left (integral_geometric a b ha hb hg) yp

include hm hm1 hl hy bound yp cost in
theorem sea_integrated :
    Integrable (fun U => sea_weight r m U * sea_total r m (fun V => (l V).row) y U) μ ∧
    (∫ U, sea_weight r m U * sea_total r m (fun V => (l V).row) y U ∂μ) ≤
      Y * Real.sqrt ((∫ U, sea_pair_weight r m l U ∂μ) / m) := by
  simpa only [integrableOn_univ,Measure.restrict_univ,sea_probability r hm hm1,one_mul] using
    sea_integrated_event r hm hm1 l y hl hy bound yp cost Set.univ

#print axioms XuGap.sea_geometric_dom
#print axioms XuGap.sea_integrated_event
#print axioms XuGap.sea_integrated
end XuGap
