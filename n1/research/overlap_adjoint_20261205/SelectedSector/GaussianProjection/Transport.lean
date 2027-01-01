import GaussianProjection.Scaled

/-! Transported comparison. For complex coupling the modulus is taken after integration of the complement. At the real coupling the absolute integrals also agree. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

def Transport (C : Matrix G G ℝ) (loc : I ↪ G) (β : ℂ) (g : ℝ) (f : (I → ℝ) → ℂ) : Prop :=
  let F := fun z => originalJoinedDensity944 (g^2 • C⁻¹) β z * f (z ∘ loc)
  let H := fun x => originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β x * f x
  let ν := originalGaussianMeasure944 C⁻¹
  Integrable F ∧ ((∫ z, F z) = ∫ x, H x) ∧
    ENNReal.ofReal ‖∫ z, F z‖ ≤ (∫⁻ x, ENNReal.ofReal ‖H x‖) ∧
    (β = (((g^2)⁻¹ : ℝ) : ℂ) →
      Integrable (fun z => f (z ∘ loc)) ν ∧
      ((∫ z, f (z ∘ loc) ∂ν) = ∫ x, H x) ∧
      ((∫⁻ z, ENNReal.ofReal ‖f (z ∘ loc)‖ ∂ν) = ∫⁻ x, ENNReal.ofReal ‖H x‖))

theorem transport (p : C.PosDef) (loc : I ↪ G) (hb : 0 < β.re) {g : ℝ} (hg : 0 < g)
    {f : (I → ℝ) → ℂ} (hf : Measurable f)
    (h : Integrable (fun z => originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β z * f z)) :
    Transport C loc β g f := by
  have v := scaled p loc hb hg hf h
  refine ⟨v.1,v.2,?_,?_⟩
  · dsimp only
    rw [v.2]
    simp only [ofReal_norm]
    exact enorm_integral_le_lintegral_enorm _
  intro e
  subst β
  have z : Measurable (fun z : G → ℝ => z ∘ loc) := by fun_prop
  have eq : (∫⁻ x, ENNReal.ofReal ‖f (x ∘ loc)‖ ∂originalGaussianMeasure944 C⁻¹) =
      ∫⁻ x, ENNReal.ofReal
        ‖originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) (((g^2)⁻¹ : ℝ) : ℂ) x * f x‖ := by
    rw [← real_norm (p.submatrix loc.injective).inv hg hf,← project p loc,
      lintegral_map hf.norm.ennreal_ofReal z]
  refine ⟨⟨(hf.comp z).aestronglyMeasurable,?_⟩,(real_read p.inv hg _).trans v.2,eq⟩
  exact (hasFiniteIntegral_iff_norm _).mpr (eq.trans_lt
    ((hasFiniteIntegral_iff_norm _).mp h.hasFiniteIntegral))

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.Transport
#print axioms XuGap.GaussianProjection.transport
