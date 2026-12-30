import OsFiniteScalar

/-!
# Density from scalar testing on a total collection of seed vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable [MeasurableSpace rotations] [BorelSpace rotations] (μ : Measure rotations)
variable [μ.IsHaarMeasure]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : rotations →* (H ≃ₗᵢ[ℂ] H)}

theorem average_total (c : ∀ v, Continuous (fun k => W k v))
    (D : Set H) (d : Dense ((Submodule.span ℂ D) : Set H))
    (M : Submodule ℂ H)
    (a : ∀ v ∈ D, ∀ f : C(rotations,ℂ), FiniteShifts f → spinAverage μ W f v ∈ M) :
    Dense (M : Set H) := by
  have e : Mᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    change z = 0
    apply d.eq_zero_of_mem_orthogonal
    have q : Submodule.span ℂ D ≤ (ℂ ∙ z)ᗮ := by
      apply Submodule.span_le.mpr
      intro v hv
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      let f : C(rotations,ℂ) := ⟨fun k => ⟪z,W k v⟫_ℂ, continuous_const.inner (c v)⟩
      have t (g : C(rotations,ℂ)) (b : FiniteShifts g) : (∫ k, g k * f k ∂μ) = 0 :=
        (average_pair μ c g v z).symm.trans
          (Submodule.inner_left_of_mem_orthogonal (a v hv g b) hz)
      have y : ⟪z,W 1 v⟫_ℂ = 0 := finite_scalar μ f t 1
      rw [map_one] at y
      exact y
    exact ((Submodule.span ℂ D).mem_orthogonal' z).mpr
      (fun v hv => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (q hv))
  have b := Submodule.topologicalClosure_eq_top_iff.mpr e
  rw [dense_iff_closure_eq]
  change (M.topologicalClosure : Set H) = univ
  rw [b]
  rfl

#print axioms OsReflection.average_total
end OsReflection
