import TargetWardResponse.Paid

/-! The forward response estimate on every IsCutoff law. The mass is only a test of that same law. -/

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

def total (β : ℝ) (m : ℕ) (R : ℝ) : ℝ := 12 * (amplitude * rate^m * √3 * R) + shiftCost β m

theorem total_mono (β : ℝ) (m : ℕ) : Monotone (total β m) := by
  have ha := amp_pos
  have hr := rate_pos
  intro r q h
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity)) (by norm_num)) le_rfl

theorem all_cutoffs (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : 1 + m * 2 < separation y x) :
    (∫ U, ‖difference x α y ρ σ t β c U‖ ∂gaugeMeasure (N*2)) ≤
        total β m (rowPrice N β c) ∧
    ‖expectation β c (insertion x α y ρ σ t β (wilsonFamily N β hc))‖ ≤
        total β m (rowPrice N β c) :=
  add_shift x α y ρ σ t β hc m d
    (contract_absolute α (fun μ a s => signedValue (x,μ) a (x,s,a) y ρ σ t β c)
      (fun _ _ _ => single_integrable y ρ σ t _ _ _ β hc)
      (fun μ a s => all_absolute (x,μ) a (x,s,a) y ρ σ t β hc m (.inl d)))

theorem response_from_mass (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : 1 + m * 2 < separation y x) {u : ℝ} (hu : 0 < u) :
    ‖expectation β c (insertion x α y ρ σ t β (wilsonFamily N β hc))‖ ≤
      total β m ((‖actualCenterPartition N β c (u : ℂ)‖ + (u^2-1)/2) / u) :=
  (all_cutoffs x α y ρ σ t β hc m d).2.trans (total_mono β m (mass_price N β hc hu))

end
end TargetWardResponse

#print axioms TargetWardResponse.total
#print axioms TargetWardResponse.total_mono
#print axioms TargetWardResponse.all_cutoffs
#print axioms TargetWardResponse.response_from_mass
