import TargetThinRank.Effective
import TargetThinRank.Adapted

/-! The adaptive tests are pulled back from the same row span. The sample vectors use bounded coefficient lists. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : I → Experiment X.R E}
variable {ν : ℕ} {U C : ℕ × ℕ → Fin ν → E} {P : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ}
    {L : ℕ × ℕ → E ≃L[ℂ] E} {B : ℝ}

def boundedRow (L : E ≃L[ℂ] E) (U : Fin ν → E) (B : ℝ) (x : E) : Prop :=
  ‖x‖ = 1 ∧ ∃ a, synthesis U a = L x ∧
    ‖a‖ ≤ 2 * (1+B)^ν * ‖L.toContinuousLinearMap‖

theorem adapted (L : ℕ × ℕ → E ≃L[ℂ] E)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0)) :
    ∃ V : ℕ × ℕ → Fin ν → E, ∀ᶠ k in stages,
      Module.finrank ℂ (plane (L k) (U k)) = ν ∧
      samples (plane (L k) (U k)) (V k) 1 ∧
      ∀ j, boundedRow (L k) (U k) B (V k j) := by
  classical
  have hn : ∀ k, ∃ v : Fin ν → E,
      Module.finrank ℂ (plane (L k) (U k)) = ν →
      samples (plane (L k) (U k)) v 1 ∧
        ∀ j, v j ∈ plane (L k) (U k) ∧ ‖v j‖ = 1 := by
    intro k
    by_cases h : Module.finrank ℂ (plane (L k) (U k)) = ν
    · obtain ⟨v,t⟩ := orthogonal h
      exact ⟨v,fun _ => t⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose V hV using hn
  refine ⟨V,?_⟩
  filter_upwards [effective L pos tri err] with k e
  obtain ⟨s,r⟩ := hV k e.1
  refine ⟨e.1,s,fun j => ?_⟩
  obtain ⟨a,t,b⟩ := e.2 _ (r j).1
  rw [(r j).2,mul_one] at b
  exact ⟨(r j).2,a,t,b⟩

end
end TargetThinRank

#print axioms TargetThinRank.boundedRow
#print axioms TargetThinRank.adapted
