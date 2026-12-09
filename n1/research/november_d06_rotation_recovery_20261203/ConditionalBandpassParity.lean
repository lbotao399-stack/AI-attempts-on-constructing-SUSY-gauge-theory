import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebra of the reflected conditional scores, not an axiom or a formal
proof of the Wilson conditional-law estimate or continuum rotation. -/
namespace D06ConditionalBandpassParity
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A symmetric bilinear pairing of a score with its mirror is an
even-minus-odd contrast. Applies in the actual real L² space. -/
theorem parityIdentity (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E)
    (symm : B y x = B x y) :
    (B (x+y) (x+y) - B (x-y) (x-y)) / 4 = B x y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, symm]
  ring

/-- Orthogonal projection on a reflection-invariant data field leaves only a
residual-residual pairing in the reflected covariance error. -/
theorem reflectedProjectionResidual (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u v u' v' : E) (h₁ : B u v' = 0) (h₂ : B v u' = 0) :
    B (u+v) (u'+v') - B u u' = B v v' := by
  simp [map_add, LinearMap.add_apply, h₁, h₂]

/-- Both arcs contribute with the same infrared zeros; the positive factor
for the return arc has its base exponent shifted by twice the roster width. -/
theorem twoArcDifference (u F R : ℝ) :
    (F + R*u^2) - 2*(F*u + R*u) + (F*u^2 + R)
      = (F+R)*(1-u)^2 := by ring

theorem wilsonCalendarMargin :
    (4*(109845/64000:ℚ)-3)*((15:ℚ)/16) = 37107/10240 ∧
    (3:ℚ)<37107/10240 := by norm_num

end D06ConditionalBandpassParity
