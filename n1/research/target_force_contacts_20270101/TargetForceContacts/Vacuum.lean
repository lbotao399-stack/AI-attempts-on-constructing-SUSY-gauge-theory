import TargetForceContacts.Equation

/-! One vacuum density pays the absolute centered fermion equation. There is no index or susceptibility condition. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
local notation "C₀" => onSpin (N := N) chargeConj
variable (i : Component N) (v : GaugeField (N*2) → Component N → ℂ)

theorem eq_measurable (β : ℝ) (hc : IsCutoff c)
    (hv : ∀ l, ContinuousOn (fun U => v U l) {U | Regular (fermionLinks U)}) :
    AEStronglyMeasurable (joint β c (eqMark i v)) (gaugeMeasure (N*2)) := by
  refine measured_joint β hc _ fun j l => ?_
  have k : ContinuousOn actualD {U : GaugeField (N*2) | Regular (fermionLinks U)} :=
    (overlap_continuous (opposite N)).comp links_continuous.continuousOn fun _ h => h
  exact (((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous).comp_continuousOn k).mul (hv l)

theorem paid (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : ∀ U, wilsonWeight β c U ≠ 0 → ∀ l, v U l ≠ 0 → 1 + m * 2 < separation i.1 l.1)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ U, wilsonWeight β c U ≠ 0 → ∑ l, ‖v U l‖^2 ≤ B^2)
    (U : GaugeField (N*2)) :
    ‖joint β c (eqMark i v) U‖ ≤ (256 * rho^m * B) * ‖price β c 0 U‖ := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [joint, nativeDensity, price, jetDensity, hw]
  rw [ordered_evaluation i v β hc, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (equation_bound (opposite N) _ ((wilsonFamily N β hc).regular U hw) i (v U) m
      (d U hw) hB (hv U hw)) (norm_nonneg _)

theorem vacuum_cost (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (hc₀ : ∀ l, ContinuousOn (fun U => v U l) {U | Regular (fermionLinks U)})
    (d : ∀ U, wilsonWeight β c U ≠ 0 → ∀ l, v U l ≠ 0 → 1 + m * 2 < separation i.1 l.1)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ U, wilsonWeight β c U ≠ 0 → ∑ l, ‖v U l‖^2 ≤ B^2) :
    Integrable (joint β c (eqMark i v)) (gaugeMeasure (N*2)) ∧
    (∫ U, ‖joint β c (eqMark i v) U‖ ∂gaugeMeasure (N*2)) ≤ 256 * rho^m * B := by
  have a := (budget_integrable β hc (μ := gaugeMeasure (N*2)) le_rfl 0).const_mul
    (256 * rho^m * B)
  have u := ae_of_all (gaugeMeasure (N*2)) (paid i v β hc m d hB hv)
  have k := a.mono' (eq_measurable i v β hc hc₀) u
  refine ⟨k, (integral_mono_ae k.norm a u).trans ?_⟩
  rw [integral_const_mul]
  change _ * budget β c 0 (gaugeMeasure (N*2)) ≤ _
  rw [budget_eq β hc 0 (by decide), zero_coeff N β hc, norm_one, mul_one]

end
end TargetForceContacts

#print axioms TargetForceContacts.eq_measurable
#print axioms TargetForceContacts.paid
#print axioms TargetForceContacts.vacuum_cost
