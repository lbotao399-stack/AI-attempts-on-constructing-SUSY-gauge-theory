import TargetMassCoefficients.Insertion

/-! The normalized ordered integral and the actual Paper expectation agree without a change of fit. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem to_expectation (β : ℝ) (c : SU2 → ℝ) (L : GaugeField (N * 2) → FieldOp N) :
    (∫ U, joint β c L U ∂gaugeMeasure (N * 2)) =
      expectation β c (fun U => mark (L U)) := by
  unfold joint
  rw [integral_div]
  rfl

theorem measured_joint (β : ℝ) (hc : IsCutoff c) (L : GaugeField (N * 2) → FieldOp N)
    (hL : ∀ i j, ContinuousOn (fun U => L U i j) {U | Regular (fermionLinks U)}) :
    AEStronglyMeasurable (joint β c L) (gaugeMeasure (N * 2)) := by
  let R := {U : GaugeField (N * 2) | Regular (fermionLinks U)}
  let F := fun U => Matrix.of (fun i j => (R.indicator (fun V => L V i j)) U)
  have g := variable_mark β hc F fun i j => (mask_measurable (hL i j)).1.aestronglyMeasurable
  have e : joint β c L = joint β c F := by
    funext U
    by_cases hw : wilsonWeight β c U = 0
    · simp [joint, nativeDensity, hw]
    have a : U ∈ R := (wilsonFamily N β hc).regular U hw
    have b : F U = L U := by
      ext i j
      exact Set.indicator_of_mem a (fun V => L V i j)
    rw [joint, joint, b]
  rw [e]
  exact g

theorem center_total (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c) :
    Integrable (centerSize (N := N) β c) (gaugeMeasure (N * 2)) ∧
    (∫ U, centerSize β c U ∂gaugeMeasure (N * 2)) ≤ 2 * √‖actualCenterSecond N β c‖ := by
  have i := budget_integrable β hc (μ := gaugeMeasure (N * 2)) le_rfl 0
  have v := center_weight β hc s (μ := gaugeMeasure (N * 2)) le_rfl (fun _ => 1)
    (by simpa using i)
  simp only [one_pow, abs_one, one_mul] at v
  have k := budget_eq (N := N) β hc 0 (by decide)
  rw [zero_coeff N β hc, norm_one] at k
  unfold budget at k
  rw [k, one_mul, budget_eq β hc 2 le_rfl, center_second_coeff] at v
  exact v

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.to_expectation
#print axioms TargetMassCoefficients.measured_joint
#print axioms TargetMassCoefficients.center_total
