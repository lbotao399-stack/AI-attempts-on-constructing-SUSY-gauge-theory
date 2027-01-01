import ChargeLimit.Bulk.Tilt

/-! The centered exponential moment even with the pure Wilson numerator is at most the physical vacuum mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def barrier (H : Estimates c) (β : ℝ) (U : GaugeField (N*2)) :=
  Real.exp (tilt β U - charge H N β) * wilsonWeight β c U

lemma barrier_cont (H : Estimates c) (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    Continuous (barrier (N:=N) H β) :=
  ((tilt_cont _ _).sub continuous_const).rexp.mul (wilsonFamily N β hc).continuous

lemma barrier_nonneg (H : Estimates c) (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    0 ≤ barrier H β U :=
  mul_nonneg (Real.exp_pos _).le ((wilsonFamily N β hc).nonneg U)

theorem moment (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β) :
    (∫ U, barrier H β U ∂gaugeMeasure (N*2)) ≤ fermionic N β c := by
  have he (U : GaugeField (N*2)) :
      barrier H β U =
        Real.exp (-charge H N β) * (fieldFactor N (β/2) * wilsonWeight (β/2) c U) := by
    rw [← tilt_weight β hc,barrier,← mul_assoc,← Real.exp_add,sub_eq_neg_add]
  simp_rw [he,integral_const_mul]
  change Real.exp _ * (fieldFactor _ _ * bosonic N (β/2) c) ≤ _
  have h := Real.exp_le_exp.mpr (half_log H N hb)
  rw [Real.exp_add,Real.exp_add,Real.exp_log (pure_pos _ _ hc),
    Real.exp_log (Minor.comparison N β hc).1] at h
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

end ChargeLimit.Bulk
