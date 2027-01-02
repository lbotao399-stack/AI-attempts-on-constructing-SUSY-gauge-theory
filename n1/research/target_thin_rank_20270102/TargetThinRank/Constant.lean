import TargetThinRank.Decode

/-! A finite inverse bound with no Gram hypothesis and no division by a measured response. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

theorem bound [FiniteDimensional ℂ E] (F : I → E →L[ℂ] ℂ)
    (h : IsCompl (common F) K) :
    ∃ (s : Finset I) (C : ℝ), 0 < C ∧ screen F s = common F ∧
    ∀ x : E, ∀ δ : ℝ, 0 ≤ δ → (∀ i ∈ s, ‖F i x‖ ≤ δ) →
      ‖x - (common F).projection K h x‖ ≤ C * δ := by
  obtain ⟨s,hs⟩ := detect F
  obtain ⟨T,t⟩ := decode hs h
  refine ⟨s,1 + ‖T‖,by positivity,hs,?_⟩
  intro x δ p a
  have e : ‖sample F s x‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg p).mpr fun i => a i i.2
  rw [← t x]
  exact (T.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    e (norm_nonneg _) (by positivity))

end
end TargetThinRank

#print axioms TargetThinRank.bound
