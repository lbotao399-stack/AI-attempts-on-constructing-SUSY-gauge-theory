import TargetThinNull.Coherent

/-! Take the top label only after lifting the full equation. The label projection may drop rank in either direction. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H K : Submodule ℂ E} {Y : ℕ → Submodule ℂ E}
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {J : Type}

theorem projected_lift [FiniteDimensional ℂ E] (test : directions H Y)
    (dim : ∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q))
    (P : E →ₗ[ℂ] B) (r : J → H) :
    ∃ t : ℕ → J → E, (∀ q j, t q j ∈ Y q) ∧
      ∀ j, Tendsto (fun q => P (t q j)) atTop (𝓝 (P (r j))) := by
  obtain ⟨K,h⟩ := H.exists_isCompl
  obtain ⟨A,m,_,c⟩ := coherent test dim h
  exact ⟨fun q j => A q (r j),fun q j => m q _,
    fun j => (P.continuous_of_finiteDimensional.tendsto (r j)).comp (((ContinuousLinearMap.apply ℂ E (r j)).continuous.tendsto H.subtypeL).comp c)⟩

theorem top_error [FiniteDimensional ℂ E] [Fintype J] (test : directions H Y)
    (dim : ∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q))
    (P : E →ₗ[ℂ] B) (r : J → H) :
    ∃ (e : ℕ → ℝ) (t : ℕ → J → E), (∀ q, 0 ≤ e q) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ q j, t q j ∈ Y q ∧ ‖P (t q j) - P (r j)‖ ≤ e q := by
  obtain ⟨t,m,c⟩ := projected_lift test dim P r
  refine ⟨fun q => ∑ j, ‖P (t q j) - P (r j)‖,t,
    fun q => Finset.sum_nonneg fun _ _ => norm_nonneg _,?_,fun q j => ⟨m q j,?_⟩⟩
  · simpa using tendsto_finsetSum Finset.univ (fun j _ =>
      ((c j).sub (tendsto_const_nhds (x := P (r j)))).norm)
  · exact Finset.single_le_sum (f := fun i => ‖P (t q i) - P (r i)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)

end
end TargetThinNull

#print axioms TargetThinNull.projected_lift
#print axioms TargetThinNull.top_error
