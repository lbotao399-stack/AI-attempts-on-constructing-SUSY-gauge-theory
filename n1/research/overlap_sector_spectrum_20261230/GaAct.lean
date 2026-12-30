import GaCommutant
import VaEnd

/-!
# Elementary conjugation, inverse and state preservation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L} {G : T.H ≃ₗᵢ[ℂ] T.H}

theorem apply_act (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B : T.H →L[ℂ] T.H) (v : T.H) :
    act T G B v = G (B (G.symm v)) := rfl

theorem conjugate (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B : T.H →L[ℂ] T.H) (v : T.H) :
    act T G B (G v) = G (B v) := by rw [apply_act,G.symm_apply_apply]

theorem inverse (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B : T.H →L[ℂ] T.H) :
    act T G.symm (act T G B) = B := by
  apply ContinuousLinearMap.ext
  intro v
  rw [apply_act,G.symm_symm,conjugate,G.symm_apply_apply]

theorem norm_act_le (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B : T.H →L[ℂ] T.H) :
    ‖act T G B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  obtain ⟨w,rfl⟩ := G.surjective v
  rw [conjugate,G.norm_map,G.norm_map]
  exact B.le_opNorm _

theorem star_act (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B : T.H →L[ℂ] T.H) :
    act T G B.adjoint = (act T G B).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := G.surjective v
  apply ext_inner_left ℂ
  intro w
  obtain ⟨w,rfl⟩ := G.surjective w
  rw [conjugate,ContinuousLinearMap.adjoint_inner_right,conjugate,G.inner_map_map,
    G.inner_map_map,ContinuousLinearMap.adjoint_inner_right]

theorem state (m : Implements T M γ G) (B : T.H →L[ℂ] T.H) :
    ⟪(T.Ω : T.H),act T G B T.Ω⟫_ℂ = ⟪(T.Ω : T.H),B T.Ω⟫_ℂ := by
  have v : G (T.Ω : T.H) = T.Ω := m [] (fun _ h => by simp at h)
  have k := G.inner_map_map (T.Ω : T.H) (B T.Ω)
  rw [← conjugate T G B,v] at k
  exact k

#print axioms SectorSymmetry.apply_act
#print axioms SectorSymmetry.conjugate
#print axioms SectorSymmetry.inverse
#print axioms SectorSymmetry.norm_act_le
#print axioms SectorSymmetry.star_act
#print axioms SectorSymmetry.state
end SectorSymmetry
