import TargetWardResponse.ShiftLaw

/-! The shifted part costs only the original empty coefficient. No resolvent or susceptibility estimate enters. -/

namespace TargetWardResponse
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
open TargetForceContacts
variable (x : Paper.Lattice N) (α : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def shiftCost (β : ℝ) (m : ℕ) := (24 * |β|) * (256 * rho^m * √3)

theorem shift_pointwise (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : 1 + m * 2 < separation y x) (U : GaugeField (N*2)) :
    ‖law β c (shiftCentered x α y ρ σ t β) U‖ ≤ shiftCost β m * ‖price β c 0 U‖ := by
  rw [shift_law, shiftCost, mul_assoc]
  have r : 0 < rho := by norm_num [rho]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (all_colors x α β U) (by positivity))
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (one_row x y ρ σ t β hc m d u a U) (norm_nonneg _)

theorem shift_bound (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : 1 + m * 2 < separation y x) :
    Integrable (law β c (shiftCentered x α y ρ σ t β)) (gaugeMeasure (N*2)) ∧
    (∫ U, ‖law β c (shiftCentered x α y ρ σ t β) U‖ ∂gaugeMeasure (N*2)) ≤ shiftCost β m := by
  have a := (budget_integrable β hc (μ := gaugeMeasure (N*2)) le_rfl 0).const_mul (shiftCost β m)
  have u := ae_of_all (gaugeMeasure (N*2)) (shift_pointwise x α y ρ σ t β hc m d)
  have k := a.mono' (shift_measurable x α y ρ σ t β hc) u
  refine ⟨k, (integral_mono_ae k.norm a u).trans ?_⟩
  rw [integral_const_mul]
  change _ * budget β c 0 (gaugeMeasure (N*2)) ≤ _
  rw [budget_eq β hc 0 (by decide), zero_coeff N β hc, norm_one, mul_one]

end
end TargetWardResponse

#print axioms TargetWardResponse.shiftCost
#print axioms TargetWardResponse.shift_pointwise
#print axioms TargetWardResponse.shift_bound
