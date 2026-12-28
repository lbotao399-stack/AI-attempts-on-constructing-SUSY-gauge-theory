import LocalBounds.GraphWeight
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
/-! Transfer the shell table to the exact shifted Hamiltonian
using a single contraction, independent of all radius parameters. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

theorem Compose.damping_exists (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) : ∃ B : OpH, ‖B‖ ≤ 1 ∧ ∀ u : D, B (graphPower s n u) = energyWeight s n u := by
  let R := LinearMap.range (graphPower s n)
  let e : D ≃ₗ[ℂ] R := LinearEquiv.ofInjective (graphPower s n) (power_injective pos n)
  let f : R →ₗ[ℂ] H := (energyWeight s n).comp e.symm.toLinearMap
  have b (u : R) : ‖f u‖ ≤ 1 * ‖u‖ := by
    obtain ⟨v,rfl⟩ := e.surjective u
    change ‖energyWeight s n (e.symm (e v))‖ ≤ _
    rw [e.symm_apply_apply,one_mul]
    exact weight_graph pos v n
  let g := f.mkContinuous 1 b
  have d : DenseRange R.subtypeL := by
    intro x
    apply closure_mono _ (power_dense pos n x)
    rintro _ ⟨u,rfl⟩
    exact ⟨e u,rfl⟩
  let B := g.extend R.subtypeL d (show Isometry R.subtypeL from fun _ _ => rfl).isUniformInducing
  have h (u : D) : B (graphPower s n u) = energyWeight s n u := by
    change B (R.subtypeL (e u)) = _
    rw [show B (R.subtypeL (e u)) = g (e u) from ContinuousLinearMap.extend_eq _ _ _ _ _]
    change energyWeight s n (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  refine ⟨B,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,h⟩
  refine isClosed_property (power_dense pos n)
    (isClosed_le B.continuous.norm (continuous_const.mul continuous_norm)) fun u => ?_
  rw [h,one_mul]
  exact weight_graph pos u n

def Compose.graphDamping (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re) (n : ℕ) : OpH :=
  (damping_exists pos n).choose

theorem Compose.graph_damping_bound (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) : ‖graphDamping pos n‖ ≤ 1 := (damping_exists pos n).choose_spec.1

theorem Compose.graph_damping_apply (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) (u : D) : graphDamping pos n (graphPower s n u) = energyWeight s n u :=
  (damping_exists pos n).choose_spec.2 u

#print axioms XuGap.Compose.damping_exists
#print axioms XuGap.Compose.graph_damping_bound
#print axioms XuGap.Compose.graph_damping_apply
end XuGap
