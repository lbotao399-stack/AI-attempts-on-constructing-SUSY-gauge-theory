import TargetWardResponse.Array

/-! Arbitrary deterministic linear combinations of the separated response at one cutoff. -/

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

variable {ι : Type*} [Fintype ι] (x : ι → Paper.Lattice N) (α : ι → Fin 4)
variable (y : ι → Paper.Lattice N) (ρ σ t : ι → Fin 4) (w : ι → ℂ)
def panel (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ j, w j • insertion (x j) (α j) (y j) (ρ j) (σ j) (t j) β (wilsonFamily N β hc) U

theorem panel_bound (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : ∀ j, w j ≠ 0 → 1 + m * 2 < separation (y j) (x j)) :
    ‖expectation β c (panel x α y ρ σ t w β hc)‖ ≤
      (∑ j, ‖w j‖) * total β m (rowPrice N β c) := by
  let f := fun j => insertion (x j) (α j) (y j) (ρ j) (σ j) (t j) β (wilsonFamily N β hc)
  have e : law β c (panel x α y ρ σ t w β hc) =
      fun U => ∑ j, w j * law β c (f j) U := by
    funext U
    unfold panel
    rw [law_sum]
    exact Finset.sum_congr rfl fun j _ => law_smul _ _ (f j) (fun _ => w j) U
  have h : ∀ j ∈ Finset.univ, Integrable (fun U => w j * law β c (f j) U)
      (gaugeMeasure (N*2)) := by
    intro j _
    by_cases nz : w j = 0
    · simp [nz]
    exact (exact_reading _ _ _ _ _ _ β hc m (d j nz)).1.const_mul _
  rw [← reading_law, e, integral_finsetSum _ h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [integral_const_mul, norm_mul, reading_law]
  by_cases nz : w j = 0
  · simp [nz]
  exact mul_le_mul_of_nonneg_left
    (all_cutoffs _ _ _ _ _ _ β hc m (d j nz)).2 (norm_nonneg _)

end
end TargetWardResponse

#print axioms TargetWardResponse.panel
#print axioms TargetWardResponse.panel_bound
