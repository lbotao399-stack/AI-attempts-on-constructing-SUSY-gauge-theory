import XuGap.SpinRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One longitudinal block for Euclidean rotations and Lorentz boosts
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


def longPlane (a b c : ℝ) : Momentum →ₗ[ℝ] Momentum where
  toFun w := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a*w 0+b*w 3,w 1,w 2,c*w 0+a*w 3]
  map_add' x y := by
    ext j
    fin_cases j <;> simp <;> ring
  map_smul' d x := by
    ext j
    fin_cases j <;> simp <;> ring

theorem longPlane_inner (a b c : ℝ) (x y : Momentum) :
    ⟪x,longPlane a b c y⟫_ℝ =
      ⟪x,y⟫_ℝ + ((a-1)*y 0+b*y 3)*x 0 + (c*y 0+(a-1)*y 3)*x 3 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial]
  change (a*y 0+b*y 3)*x 0 + y 1*x 1 + y 2*x 2 + (c*y 0+a*y 3)*x 3 = _
  ring

theorem longPlane_dual {a b c : ℝ} (h : a^2 - b*c = 1) (x y : Momentum) :
    ⟪longPlane a (-c) (-b) x,longPlane a b c y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial]
  change (a*y 0+b*y 3)*(a*x 0 + -c*x 3) + y 1*x 1 + y 2*x 2 +
    (c*y 0+a*y 3)*(-b*x 0+a*x 3) = _
  linear_combination (y 0*x 0+y 3*x 3)*h

#print axioms XuGap.longPlane_inner
#print axioms XuGap.longPlane_dual

end XuGap
