import GaussianProjection.Fiber

/-! Pushforward of the actual probability measure onto the first block, tested against arbitrary nonnegative measurable functions. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}

theorem first (p : V.PosDef) :
    Measure.map (fun z : (I ⊕ J) → ℝ => fun i => z (.inl i)) (originalGaussianMeasure944 V⁻¹) =
      originalGaussianMeasure944 V.toBlocks₁₁⁻¹ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have pd : V.toBlocks₁₁.PosDef := p.submatrix Sum.inl_injective
  let R := fun z : (I ⊕ J) → ℝ => fun i => z (.inl i)
  have hm : Measurable R := by unfold R; fun_prop
  rw [lintegral_map hf hm,density p.inv,density pd.inv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable _).ennreal_ofReal (show Measurable (fun z => f (R z)) from hf.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ (measurable _).ennreal_ofReal hf]
  let F := fun z : (I ⊕ J) → ℝ => ENNReal.ofReal (normalized V⁻¹ z) * f (R z)
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm
  have h : MeasurePreserving E := volume_measurePreserving_sumPiEquivProdPi_symm _
  have v : Measurable (F ∘ E) :=
    (((measurable V⁻¹).ennreal_ofReal).mul (hf.comp hm)).comp E.measurable
  change (∫⁻ z, F z) = _
  rw [← h.lintegral_comp_emb E.measurableEmbedding F,Measure.volume_eq_prod]
  change (∫⁻ z, (F ∘ E) z ∂volume.prod volume) = _
  rw [lintegral_prod _ v.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ y : J → ℝ, ENNReal.ofReal (normalized V⁻¹ (Sum.elim x y)) * f x) = _
  have a : Measurable (fun y : J → ℝ => normalized V⁻¹ (Sum.elim x y)) :=
    (measurable _).comp (show Measurable (fun y : J → ℝ => Sum.elim x y)
      by
        apply measurable_pi_lambda
        intro i
        cases i with
        | inl i => exact measurable_const
        | inr i => exact measurable_pi_apply i)
  rw [lintegral_mul_const _ a.ennreal_ofReal,marginal_density p]
  rfl

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.first
