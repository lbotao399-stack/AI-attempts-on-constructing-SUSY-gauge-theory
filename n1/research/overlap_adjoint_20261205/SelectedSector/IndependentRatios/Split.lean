import IndependentRatios.Diagonal

/-! Product integrability and exact factorization with the complex Gaussian partition on each block. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}

theorem split (p : V.PosDef) (d : ∀ i j, V (.inl i) (.inr j) = 0)
    (hb : 0 < β.re) {f : (I → ℝ) → ℂ} {h : (J → ℝ) → ℂ}
    (a : Integrable fun x => originalJoinedDensity944 V.toBlocks₁₁⁻¹ β x * f x)
    (b : Integrable fun y => originalJoinedDensity944 V.toBlocks₂₂⁻¹ β y * h y) :
    let F := fun z => originalJoinedDensity944 V⁻¹ β z * (f (z ∘ Sum.inl) * h (z ∘ Sum.inr))
    Integrable F ∧ (∫ z, F z) =
      (∫ x, originalJoinedDensity944 V.toBlocks₁₁⁻¹ β x * f x) *
      (∫ y, originalJoinedDensity944 V.toBlocks₂₂⁻¹ β y * h y) := by
  intro F
  let L := fun x => originalJoinedDensity944 V.toBlocks₁₁⁻¹ β x * f x
  let R := fun y => originalJoinedDensity944 V.toBlocks₂₂⁻¹ β y * h y
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm
  have v : MeasurePreserving E := volume_measurePreserving_sumPiEquivProdPi_symm _
  have e : F ∘ E = fun z => L z.1 * R z.2 := by
    funext z
    change originalJoinedDensity944 V⁻¹ β (Sum.elim z.1 z.2) * (f z.1 * h z.2) = _
    rw [density p d hb]
    exact mul_mul_mul_comm _ _ _ _
  constructor
  · rw [← v.integrable_comp_emb E.measurableEmbedding,e,Measure.volume_eq_prod]
    exact a.mul_prod b
  rw [← v.integral_comp' F,Measure.volume_eq_prod]
  change (∫ z, (F ∘ E) z ∂volume.prod volume) = _
  rw [e]
  exact integral_prod_mul L R

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.split
