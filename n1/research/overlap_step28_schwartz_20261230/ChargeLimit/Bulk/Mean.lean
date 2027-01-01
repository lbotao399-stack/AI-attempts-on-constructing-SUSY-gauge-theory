import ChargeLimit.Bulk.Tail

/-! The tangent inequality for the exponential gives an extensive energy estimate with no unnormalized prefactor. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

lemma action_nn (U : GaugeField (N*2)) : 0 ≤ action U :=
  Finset.sum_nonneg fun _ _ => Force.energy_nonneg _

lemma mean_bound (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    {f : GaugeField (N*2) → ℝ} (hi : Integrable f (gaugeMeasure (N*2)))
    (ht : Integrable (fun U => tilt β U * f U) (gaugeMeasure (N*2)))
    (hle : ∀ U, 0 ≤ f U ∧ f U ≤ wilsonWeight β c U)
    (hv : fermionic N β c ≤ ∫ U, f U ∂gaugeMeasure (N*2)) :
    (∫ U, tilt β U * f U ∂gaugeMeasure (N*2)) ≤
      charge H N β * ∫ U, f U ∂gaugeMeasure (N*2) := by
  let z := charge H N β
  have hh (U : GaugeField (N*2)) :
      tilt β U * f U + (1-z)*f U ≤ barrier H β U := by
    rw [← add_mul,show tilt β U + (1-z) = (tilt β U - z) + 1 by ring]
    exact mul_le_mul (Real.add_one_le_exp _) (hle U).2 (hle U).1 (Real.exp_pos _).le
  have hg := (barrier_cont H β hc N).integrable_of_hasCompactSupport
    (μ:=gaugeMeasure (N*2)) (HasCompactSupport.of_compactSpace _)
  have he := (integral_mono (ht.add (hi.const_mul (1-z))) hg hh).trans
    ((moment H N hc hb).trans hv)
  simp only [Pi.add_apply] at he
  rw [integral_add ht (hi.const_mul (1-z)),integral_const_mul] at he
  change _ ≤ z * _
  linarith only [he]

theorem energy (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β) :
    β/2 * (∫ U, action U * Contact.density β c U ∂gaugeMeasure (N*2)) ≤
      charge H N β * fermionic N β c := by
  have ht := (tilt_cont N β).mul (Contact.density_continuous N β hc)
  rw [← integral_const_mul]
  simp only [← mul_assoc]
  exact mean_bound H hc hb (Contact.density_integrable N β hc)
    (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun U => ⟨Contact.density_nonneg hc U,Minor.density_le β hc U⟩) le_rfl

end ChargeLimit.Bulk
