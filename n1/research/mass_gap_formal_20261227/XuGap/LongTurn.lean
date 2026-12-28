import XuGap.LongPlane

/-!
# The real rotation whose continued position action is a longitudinal boost
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


def longTurnMap (t : ℝ) := longPlane (Real.cos t) (Real.sin t) (-Real.sin t)

theorem longTurnMap_inner (t : ℝ) (x y : Momentum) :
    ⟪longTurnMap t x,longTurnMap t y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have e : (Real.cos t)^2 - (Real.sin t)*(-Real.sin t) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  simpa only [longTurnMap,neg_neg] using longPlane_dual e x y

theorem longTurnMap_norm (t : ℝ) (x : Momentum) : ‖longTurnMap t x‖ = ‖x‖ := by
  have e := longTurnMap_inner t x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg x,norm_nonneg (longTurnMap t x)]

def longTurn (t : ℝ) : Momentum ≃ₗᵢ[ℝ] Momentum :=
  let C : Momentum →ₗᵢ[ℝ] Momentum := ⟨longTurnMap t,longTurnMap_norm t⟩
  LinearIsometryEquiv.ofSurjective C
    ((LinearMap.injective_iff_surjective (f := C.toLinearMap)).mp C.injective)

theorem longTurn_read (t : ℝ) (w : Momentum) :
    longTurn t w = longPlane (Real.cos t) (Real.sin t) (-Real.sin t) w := rfl

#print axioms XuGap.longTurnMap_inner
#print axioms XuGap.longTurnMap_norm
#print axioms XuGap.longTurn_read

end XuGap
