import TargetForceContacts.Spectator
import Paper.Step24

/-! A differentiable extension of the incoming color coefficient in both fine link matrices. -/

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
variable (z : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

private def coarse (x : Paper.Lattice N) (μ : Fin 4)
    (B : Paper.Lattice (N*2) × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :=
  B (fineSite (x - unitStep μ),μ) * B (fineSite (x - unitStep μ) + unitStep μ,μ)

theorem color_smooth (x : Paper.Lattice N) (b : Fin 3) :
    Smooth (turnColor x μ a b) := by
  have d : ContDiff ℝ 1 (coarse x μ) :=
    (contDiff_apply _ _ _).mul (contDiff_apply _ _ _)
  have s : ContDiff ℝ 1 (star : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
    (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff
  refine smooth_scalar (Ψ := fun B => (1/2:ℂ) * trace (pauli a *
    (star (coarse x μ B) * pauli b * star (star (coarse x μ B))))) ?_ (fun _ => rfl)
  exact contDiff_const.mul ((trace_smooth _).comp
    (((s.comp d).mul contDiff_const).mul (s.comp (s.comp d))))

end
end TargetForceContacts

#print axioms TargetForceContacts.color_smooth
