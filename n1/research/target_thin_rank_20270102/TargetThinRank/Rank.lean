import TargetThinRank.Width

/-! A common plane on each finite test list suffices. Passing different tests on unrelated planes would lose the dimension bound. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}

def feasible (l : Filter Ω) (A : Ω → I → E →L[ℂ] ℂ) (ν : ℕ) : Prop :=
  ∀ t : Finset I, ∀ δ : ℝ, 0 < δ → ∃ᶠ a in l, ∃ Y : Submodule ℂ E,
    ν ≤ Module.finrank ℂ Y ∧ passes (A a) t δ Y

theorem certificate [FiniteDimensional ℂ E]
    (f : ∀ i, Tendsto (fun a => A a i) l (𝓝 (F i))) :
    ∃ (s : Finset I) (δ : ℝ), 0 < δ ∧ ∀ᶠ a in l,
      ∀ Y, passes (A a) s δ Y → Module.finrank ℂ Y ≤ Module.finrank ℂ (common F) := by
  obtain ⟨K,h⟩ := Submodule.exists_isCompl (common F)
  obtain ⟨s,B,b,_,z⟩ := width h f
  have p : 0 < 1/(2*B) := by positivity
  refine ⟨s,_,p,?_⟩
  filter_upwards [z _ p] with a k Y t
  have u : B * (1/(2*B)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  exact LinearMap.finrank_le_finrank_of_injective
    (TargetThinNull.inject (R := (common F).projectionOnto K h) u (k Y t))

theorem lower_bound [FiniteDimensional ℂ E] {ν : ℕ}
    (f : ∀ i, Tendsto (fun a => A a i) l (𝓝 (F i))) (p : feasible l A ν) :
    ν ≤ Module.finrank ℂ (common F) := by
  obtain ⟨s,δ,d,z⟩ := certificate f
  obtain ⟨a,⟨Y,y,t⟩,k⟩ := ((p s δ d).and_eventually z).exists
  exact y.trans (k Y t)

end
end TargetThinRank

#print axioms TargetThinRank.feasible
#print axioms TargetThinRank.certificate
#print axioms TargetThinRank.lower_bound
