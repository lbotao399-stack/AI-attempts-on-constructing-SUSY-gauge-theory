import GaussianProjection.Fubini

/-! Integral equality for every measurable projected complex observable integrable under its smaller normalized density. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

theorem signed (p : C.PosDef) (loc : I ↪ G) (hb : 0 < β.re) {f : (I → ℝ) → ℂ}
    (hf : Measurable f)
    (h : Integrable (fun z => originalJoinedDensity944 (C.submatrix loc loc)⁻¹ β z * f z)) :
    Integrable (fun z => originalJoinedDensity944 C⁻¹ β z * f (z ∘ loc)) ∧
      (∫ z, originalJoinedDensity944 C⁻¹ β z * f (z ∘ loc)) =
        ∫ x, originalJoinedDensity944 (C.submatrix loc loc)⁻¹ β x * f x := by
  classical
  have full := (integrable p loc hb hf).mpr h
  refine ⟨full,?_⟩
  obtain ⟨e,a⟩ := complete loc
  let E := (MeasurableEquiv.piCongrLeft (fun _ : G => ℝ) e).symm
  have v : MeasurePreserving E := (volume_measurePreserving_piCongrLeft _ e).symm
  let F := fun z => originalJoinedDensity944 (C.submatrix e e)⁻¹ β z * f (fun i => z (.inl i))
  have eq : F ∘ E = fun z => originalJoinedDensity944 C⁻¹ β z * f (z ∘ loc) := by
    funext z
    change originalJoinedDensity944 (C.submatrix e e)⁻¹ β (z ∘ e) * f (fun i => z (e (.inl i))) = _
    rw [reindexed]
    simp only [a,Function.comp_def]
  have hF : Integrable F := (v.integrable_comp_emb E.measurableEmbedding).mp (by rw [eq]; exact full)
  have w := split (p.submatrix e.injective) hb f hF
  have u : (C.submatrix e e).toBlocks₁₁ = C.submatrix loc loc := by
    ext i j
    change C (e (.inl i)) (e (.inl j)) = C (loc i) (loc j)
    rw [a,a]
  rw [u] at w
  rw [← eq]
  exact (v.integral_comp' F).trans w

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.signed
