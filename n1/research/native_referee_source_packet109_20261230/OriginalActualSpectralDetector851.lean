import Mathlib

noncomputable section
open scoped InnerProductSpace

namespace OriginalActualSpectralDetector851

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I : Type*}

/-- For the fixed finite original free-label coordinate space, finitely many of
the physical zero-integral Fourier-window detector maps have exactly the
same kernel as their full family. The physical maps and their separating
property are inputs; this lemma selects their actual indices. -/
theorem finiteDetectorKernel (F : I → V →ₗ[ℂ] H) :
    ∃ s : Finset I, (⨅ i ∈ s, LinearMap.ker (F i)) =
      ⨅ i, LinearMap.ker (F i) := by
  classical
  let K (s : Finset I) : Submodule ℂ V := ⨅ i ∈ s, LinearMap.ker (F i)
  obtain ⟨M, ⟨s, rfl⟩, hm⟩ :=
    IsArtinian.set_has_minimal (R := ℂ) (M := V) (Set.range K)
      ⟨K ∅, ⟨∅, rfl⟩⟩
  refine ⟨s, le_antisymm ?_ ?_⟩
  · apply le_iInf
    intro i
    have hle : K (insert i s) ≤ K s := by
      apply le_iInf
      intro j
      apply le_iInf
      intro hj
      exact (iInf_le _ j).trans (iInf_le _ (Finset.mem_insert_of_mem hj))
    have he : K (insert i s) = K s := by
      by_contra h
      exact hm _ ⟨insert i s, rfl⟩ (lt_of_le_of_ne hle h)
    change K s ≤ LinearMap.ker (F i)
    rw [← he]
    exact (iInf_le _ i).trans (iInf_le _ (Finset.mem_insert_self i s))
  · apply le_iInf
    intro i
    apply le_iInf
    intro _
    exact iInf_le _ i

/-- The finite actual spectral readout uses the same positive sum of squared
Hilbert vacuum-vector norms, with no subtraction or auxiliary sign. -/
theorem finiteDetectorDiagonal (F : I → V →ₗ[ℂ] H)
    (N : Submodule ℂ V)
    (hsep : ∀ v, (∀ i, F i v = 0) → v ∈ N) :
    ∃ s : Finset I, ∀ v, (∑ i ∈ s, ‖F i v‖ ^ 2) = 0 → v ∈ N := by
  classical
  obtain ⟨s, hs⟩ := finiteDetectorKernel F
  refine ⟨s, fun v hv => hsep v ?_⟩
  have hm : v ∈ (⨅ i ∈ s, LinearMap.ker (F i)) := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro i hi
    have hle : ‖F i v‖ ^ 2 ≤ ∑ j ∈ s, ‖F j v‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖F j v‖ ^ 2) (fun j _ => sq_nonneg _) hi
    rw [hv] at hle
    have hn : ‖F i v‖ = 0 := by nlinarith [norm_nonneg (F i v)]
    exact norm_eq_zero.mp hn
  rw [hs] at hm
  simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hm

#print axioms finiteDetectorKernel
#print axioms finiteDetectorDiagonal

end OriginalActualSpectralDetector851
