import TargetThinRank.Plane
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Extend individual coordinates at their range norms. This is a finite-row construction and does not require surjectivity onto the ambient field space. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {U : Fin ν → E} {B b : ℝ}

theorem extend_component (h : TargetThinRank.lower U b) (hb : 0 < b) (i : Fin ν) :
    ∃ f : E →L[ℂ] ℂ, ‖f‖ ≤ b⁻¹ ∧ ∀ a, f (synthesis U a) = a i := by
  let M := LinearMap.range (synthesis U)
  let e : (Fin ν → ℂ) ≃ₗ[ℂ] M :=
    LinearEquiv.ofInjective (synthesis U) (TargetThinRank.independent h hb)
  let l : M →ₗ[ℂ] ℂ := (LinearMap.proj i).comp e.symm.toLinearMap
  have right (a) : l (e a) = a i := by
    change e.symm (e a) i = a i
    rw [e.symm_apply_apply]
  have bound : ∀ x : M, ‖l x‖ ≤ b⁻¹ * ‖x‖ := by
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [right]
    exact (norm_le_pi_norm a i).trans ((le_inv_mul_iff₀ hb).mpr (h a))
  let L := l.mkContinuous b⁻¹ bound
  obtain ⟨f,hf,hn⟩ := exists_extension_norm_eq M L
  refine ⟨f,hn.le.trans (LinearMap.mkContinuous_norm_le l (by positivity) bound),?_⟩
  intro a
  exact (hf (e a)).trans (right a)

end
end TargetThinRows

#print axioms TargetThinRows.extend_component
