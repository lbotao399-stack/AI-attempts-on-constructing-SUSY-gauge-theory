import ChargeLimit.Bulk.Moment

/-! An extensive action tail survives even the absolute Wilson comparison with the true massless normalization. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def outside (H : Estimates c) (N : ℕ+) (β q : ℝ) :=
  {U : GaugeField (N*2) | charge H N β + q ≤ tilt β U}

lemma measurable_outside (H : Estimates c) (N : ℕ+) (β q : ℝ) :
    MeasurableSet (outside H N β q) :=
  (isClosed_le continuous_const (tilt_cont _ _)).measurableSet

theorem tail (H : Estimates c) (N : ℕ+) (hc : IsCutoff c)
    (hb : 2*H.threshold ≤ β) (q : ℝ) :
    (∫ U in outside H N β q, wilsonWeight β c U ∂gaugeMeasure (N*2)) ≤
      Real.exp (-q) * fermionic N β c := by
  have hi := (barrier_cont H β hc N).integrable_of_hasCompactSupport
    (μ:=gaugeMeasure (N*2)) (HasCompactSupport.of_compactSpace _)
  rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),← integral_const_mul]
  refine le_trans ?_ (moment H N hc hb)
  refine le_trans ?_ (setIntegral_le_integral (s:=outside H N β q) hi
    (Eventually.of_forall (barrier_nonneg H _ hc)))
  refine setIntegral_mono_on ((Minor.pure_integrable N β hc).const_mul _).integrableOn
    hi.integrableOn (measurable_outside _ _ _ _) fun U hu => ?_
  change charge H N β + q ≤ tilt β U at hu
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show q ≤ tilt β U - charge H N β by
    linarith only [hu])) ((wilsonFamily N β hc).nonneg _)

theorem vacuum_tail (H : Estimates c) (N : ℕ+) (hc : IsCutoff c)
    (hb : 2*H.threshold ≤ β) (q : ℝ) :
    (∫ U in outside H N β q, Contact.density β c U ∂gaugeMeasure (N*2)) / fermionic N β c ≤
      Real.exp (-q) := by
  refine (div_le_iff₀ (Minor.comparison N β hc).1).mpr (le_trans ?_ (tail H N hc hb q))
  exact setIntegral_mono_on (Contact.density_integrable N β hc).integrableOn
    (Minor.pure_integrable N β hc).integrableOn (measurable_outside _ _ _ _)
    (fun U _ => Minor.density_le β hc U)

end ChargeLimit.Bulk
