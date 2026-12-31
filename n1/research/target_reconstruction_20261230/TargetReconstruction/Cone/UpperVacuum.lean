import TargetReconstruction.Cone.CurrentSmall

/-!
# `RightUpperVacuum`

`UpperVacuum` assumes all rotations (`Euclidean`), so it cannot be used where the rotations are still to be derived from the stress tensor and the cone; this version assumes the right angles only.
-/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}

/-- The vacuum clause from its upper half, with the right angles only. No thin word, no cone and no induction is used. -/
theorem rightUpperVacuum : RightUpperVacuum := by
  intro V _ _ o o' G j d δ δstar z y w h t l f
  have hd : Derives G d := l.derivative
  obtain ⟨η, b, φ, hη, hb, hφ, c, hc, hm⟩ := massNode
  have S := fun α => signNode _ _ c _ (current_heat h (cur j z y α) hη hb hφ) hc hm
    ((current_of wordsNode powerNode) V o G d _ _ h hd (farNode V o G h) (flows t l f.flux α) η b φ hη hb hφ)
  refine ⟨f.flux, fun α => Complex.ext ?_ (S α).1⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun α _ => (S α).2).1 (le_antisymm f.vacuum (Finset.sum_nonneg fun α _ => (S α).2)) α (Finset.mem_univ α)

end
end TargetReconstruction.Cone
