import IndependentRatios.Projection

/-! Both observables initially live on the same carrier. Independence uses their actual projections and retains the full common normalization. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}
variable (p : C.PosDef) (a : I ↪ G) (b : J ↪ G) (d : ∀ i j, C (a i) (b j) = 0)
  (hb : 0 < β.re) {f : (I → ℝ) → ℂ} {h : (J → ℝ) → ℂ}
  (hf : Measurable f) (hh : Measurable h)

include p d hb hf hh in
theorem joint
    (u : Integrable fun z => originalJoinedDensity944 C⁻¹ β z * f (z ∘ a))
    (v : Integrable fun z => originalJoinedDensity944 C⁻¹ β z * h (z ∘ b)) :
    let F := fun z => originalJoinedDensity944 C⁻¹ β z * (f (z ∘ a) * h (z ∘ b))
    Integrable F ∧ (∫ z, F z) =
      (∫ z, originalJoinedDensity944 C⁻¹ β z * f (z ∘ a)) *
      (∫ z, originalJoinedDensity944 C⁻¹ β z * h (z ∘ b)) := by
  have x := (GaussianProjection.integrable p a hb hf).mp u
  have y := (GaussianProjection.integrable p b hb hh).mp v
  have w := selected p a b d hb hf hh x y
  rw [(GaussianProjection.signed p a hb hf x).2,(GaussianProjection.signed p b hb hh y).2]
  exact w

include p d hb hf hh in
theorem scaled {g : ℝ} (hg : 0 < g)
    (u : Integrable fun z => originalJoinedDensity944 (g^2 • C⁻¹) β z * f (z ∘ a))
    (v : Integrable fun z => originalJoinedDensity944 (g^2 • C⁻¹) β z * h (z ∘ b)) :
    let Q := originalJoinedDensity944 (g^2 • C⁻¹) β
    let F := fun z => Q z * (f (z ∘ a) * h (z ∘ b))
    Integrable F ∧ (∫ z, F z) =
      (∫ z, Q z * f (z ∘ a)) * (∫ z, Q z * h (z ∘ b)) := by
  rw [← GaussianProjection.scale p (pow_pos hg 2)] at u v ⊢
  exact joint (originalPositiveCovarianceScale944 p (inv_pos.mpr (pow_pos hg 2))) a b
    (fun i j => by rw [Matrix.smul_apply,d,smul_zero]) hb hf hh u v

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.joint
#print axioms XuGap.IndependentRatios.scaled
