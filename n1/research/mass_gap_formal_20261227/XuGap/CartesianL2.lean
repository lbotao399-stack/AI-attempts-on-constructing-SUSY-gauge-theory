import XuGap.AngularSupport
import XuGap.CartesianGenerator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The finite-dimensional angular Hilbert space as an actual subspace of L²
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularProbability_prob angularProbability_support
variable (d : ℕ)

theorem angular_borel : BorelSpace UnitSphere₃ :=
  Subtype.borelSpace {w : Momentum | ‖w‖ = 1}

attribute [local instance] angular_borel

def angularL2 : centeredAngles uniformAngle d →ₗ[ℂ] Lp ℂ 2 angularProbability :=
  (ContinuousMap.toLp 2 angularProbability ℂ).toLinearMap.comp
    (centeredAngles uniformAngle d).subtype

theorem angularL2_injective : Function.Injective (angularL2 d) := by
  intro f g h
  exact Subtype.ext (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
    (E := ℂ) angularProbability h)

abbrev AngularHilbert := LinearMap.range (angularL2 d)

theorem angularHilbert_finite : FiniteDimensional ℂ (AngularHilbert d) := by
  letI := centeredAngles_finite uniformAngle d
  exact LinearMap.finiteDimensional_range (angularL2 d)

def angleIso : centeredAngles uniformAngle d ≃ₗ[ℂ] AngularHilbert d :=
  LinearEquiv.ofInjective _ (angularL2_injective d)

def angularRead : AngularHilbert d →ₗ[ℂ] AngleTest :=
  (centeredAngles uniformAngle d).subtype.comp (angleIso d).symm.toLinearMap

theorem angularRead_centered (f : AngularHilbert d) :
    angularRead d f ∈ centeredAngles uniformAngle d := ((angleIso d).symm f).property

theorem angularRead_lift (f : AngularHilbert d) :
    ContinuousMap.toLp 2 angularProbability ℂ (angularRead d f) = f.val :=
  LinearEquiv.ofInjective_symm_apply (angularL2 d) (h := angularL2_injective d) f

theorem angularRead_inner (f g : AngularHilbert d) :
    (∫ ω, conj (angularRead d f ω) * angularRead d g ω ∂uniformAngle.μ) = ⟪f,g⟫_ℂ := by
  rw [Submodule.coe_inner,← angularRead_lift d f,← angularRead_lift d g,
    MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [mul_comm (conj _)]
  rfl

#print axioms XuGap.angular_borel
#print axioms XuGap.angularL2_injective
#print axioms XuGap.angularHilbert_finite
#print axioms XuGap.angularRead_centered
#print axioms XuGap.angularRead_lift
#print axioms XuGap.angularRead_inner

end XuGap
