import GaussianProjection.Lift

/-! Fubini for the signed normalized density. The complementary Gaussian coordinates are integrated in the same joint measure. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}

theorem split (p : V.PosDef) (hb : 0 < β.re) (f : (I → ℝ) → ℂ)
    (h : Integrable (fun z => originalJoinedDensity944 V⁻¹ β z * f (fun i => z (.inl i)))) :
    (∫ z, originalJoinedDensity944 V⁻¹ β z * f (fun i => z (.inl i))) =
      ∫ x, originalJoinedDensity944 V.toBlocks₁₁⁻¹ β x * f x := by
  let F := fun z => originalJoinedDensity944 V⁻¹ β z * f (fun i => z (.inl i))
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm
  have v : MeasurePreserving E := volume_measurePreserving_sumPiEquivProdPi_symm _
  have w : Integrable (F ∘ E) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (v.integrable_comp_emb E.measurableEmbedding).mpr h
  change (∫ z, F z) = _
  rw [← v.integral_comp' F,Measure.volume_eq_prod]
  change (∫ z, (F ∘ E) z ∂volume.prod volume) = _
  rw [integral_prod _ w]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change (∫ y : J → ℝ, originalJoinedDensity944 V⁻¹ β (Sum.elim x y) * f x) = _
  rw [integral_mul_const,fiber p hb]

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.split
