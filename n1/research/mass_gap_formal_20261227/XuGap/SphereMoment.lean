import XuGap.SphereLaw

/-!
# Moving an angular rotation to the opposite test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable (ρ : SphereLaw) (g : Momentum ≃ₗᵢ[ℝ] Momentum) (f h : AngleTest)

theorem sphereTurn_continuous : Continuous (sphereTurn g) :=
  (g.continuous.comp continuous_subtype_val).subtype_mk _

def reangle (g : Momentum ≃ₗᵢ[ℝ] Momentum) (f : AngleTest) : AngleTest :=
  ⟨fun ω => f (sphereTurn g ω),f.continuous.comp (sphereTurn_continuous g)⟩

theorem sphereTurn_symm (ω : UnitSphere₃) : sphereTurn g.symm (sphereTurn g ω) = ω :=
  Subtype.ext (g.symm_apply_apply _)

theorem SphereLaw.invariant {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : UnitSphere₃ → Y) : (∫ ω, F (sphereTurn g ω) ∂ρ.μ) = ∫ ω, F ω ∂ρ.μ := by
  let e : UnitSphere₃ ≃ᵐ UnitSphere₃ :=
    { toFun := sphereTurn g
      invFun := sphereTurn g.symm
      left_inv := sphereTurn_symm g
      right_inv := sphereTurn_symm g.symm
      measurable_toFun := (ρ.rotate g).measurable
      measurable_invFun := (ρ.rotate g.symm).measurable }
  exact (ρ.rotate g).integral_comp e.measurableEmbedding F

theorem SphereLaw.shift :
    ρ.moment h (reangle g f) = ρ.moment f (reangle g.symm h) := by
  change (∫ ω, h ω * f (sphereTurn g ω) ∂ρ.μ) = ∫ ω, f ω * h (sphereTurn g.symm ω) ∂ρ.μ
  rw [← ρ.invariant g (fun ω => f ω * h (sphereTurn g.symm ω))]
  simp_rw [sphereTurn_symm,mul_comm (h _)]

theorem SphereLaw.moment_cost : ‖ρ.moment h f‖ ≤ ‖h‖ * ‖f‖ := by
  letI := ρ.prob
  have w : ∀ᵐ ω ∂ρ.μ, ‖h ω * f ω‖ ≤ ‖h‖ * ‖f‖ :=
    Eventually.of_forall fun ω => (norm_mul_le _ _).trans (mul_le_mul
      (h.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  simpa [moment] using norm_integral_le_of_norm_le_const w

def SphereLaw.test (h : AngleTest) : AngleTest →L[ℂ] ℂ :=
  (ρ.moment h).mkContinuous ‖h‖ (fun f => ρ.moment_cost f h)

theorem SphereLaw.weak_deriv {u : ℝ → AngleTest} {x : ℝ} (a : HasDerivAt u f x) :
    HasDerivAt (fun t => ρ.moment h (u t)) (ρ.moment h f) x :=
  ((ρ.test h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x a

#print axioms XuGap.sphereTurn_continuous
#print axioms XuGap.sphereTurn_symm
#print axioms XuGap.SphereLaw.invariant
#print axioms XuGap.SphereLaw.shift
#print axioms XuGap.SphereLaw.moment_cost
#print axioms XuGap.SphereLaw.weak_deriv

end XuGap
