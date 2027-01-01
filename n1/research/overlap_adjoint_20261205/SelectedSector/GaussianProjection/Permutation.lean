import GaussianProjection.Reindex

/-! Normalized Gaussian pushforward under arbitrary permutations and changes of index type. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

theorem rearrange (e : I ≃ G) (C : Matrix G G ℝ) (z : G → ℝ) :
    normalized (C.submatrix e e)⁻¹ (z ∘ e) = normalized C⁻¹ z := by
  have h := reindexed e C 1 z
  rw [unit,unit] at h
  exact Complex.ofReal_injective h

theorem reorder (e : I ≃ G) (p : C.PosDef) :
    Measure.map (fun z : G → ℝ => z ∘ e) (originalGaussianMeasure944 C⁻¹) =
      originalGaussianMeasure944 (C.submatrix e e)⁻¹ := by
  let E := (MeasurableEquiv.piCongrLeft (fun _ : G => ℝ) e).symm
  have v : MeasurePreserving E := (volume_measurePreserving_piCongrLeft _ e).symm
  have hm : Measurable (fun z : G → ℝ => z ∘ e) := E.measurable
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm,density p.inv,density (p.submatrix e.injective).inv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable _).ennreal_ofReal
      (show Measurable (fun z : G → ℝ => f (z ∘ e)) from hf.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ (measurable _).ennreal_ofReal hf]
  have h := v.lintegral_comp_emb E.measurableEmbedding
    ((fun z => ENNReal.ofReal (normalized (C.submatrix e e)⁻¹ z)) * f)
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (normalized C⁻¹ z) * f (z ∘ e) =
    ENNReal.ofReal (normalized (C.submatrix e e)⁻¹ (z ∘ e)) * f (z ∘ e)
  rw [rearrange]

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.rearrange
#print axioms XuGap.GaussianProjection.reorder
