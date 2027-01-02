import TargetThinRank.Fit
import TargetThinRank.Frame

/-! Only a fixed number of adapted row combinations must be tested at any one cutoff. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {ν : ℕ} {D δ : ℝ}

def samples (H : Submodule ℂ E) (U : Fin ν → E) (D : ℝ) : Prop :=
  ∀ x ∈ H, ∃ a, synthesis U a = x ∧ ‖a‖ ≤ D * ‖x‖

theorem finite_test {U : Fin ν → E} (h : samples H U D)
    {g : E →L[ℂ] ℂ} (a : ∀ j, ‖g (U j)‖ ≤ δ) :
    ∀ x ∈ H, ‖g x‖ ≤ (ν * D * δ) * ‖x‖ := by
  intro x hx
  obtain ⟨v,r,p⟩ := h x hx
  change (∑ j, v j • U j) = x at r
  calc
    ‖g x‖ = ‖∑ j, v j • g (U j)‖ := by rw [← r,map_sum]; simp
    _ ≤ ∑ _ : Fin ν, (D * ‖x‖) * δ := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm v j).trans p) (a j) (norm_nonneg _)
        ((norm_nonneg v).trans p)
    _ = _ := by simp; ring

end
end TargetThinRank

#print axioms TargetThinRank.samples
#print axioms TargetThinRank.finite_test
