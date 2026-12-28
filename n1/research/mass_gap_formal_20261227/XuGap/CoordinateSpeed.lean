import XuGap.CoordinateTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivative of each plane motion in the ambient norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {i j k : Fin 4}

def coordinateSpeed (p : PlanePair) : Momentum →L[ℝ] Momentum :=
  (EuclideanSpace.proj p.2 : Momentum →L[ℝ] ℝ).smulRight (euclidAxis p.1) -
    (EuclideanSpace.proj p.1 : Momentum →L[ℝ] ℝ).smulRight (euclidAxis p.2)

theorem coordinateSpeed_read (p : PlanePair) (w : Momentum) :
    coordinateSpeed p w = w p.2 • euclidAxis p.1 - w p.1 • euclidAxis p.2 := rfl

theorem turn_deriv (p : PlanePair) (w : Momentum) :
    HasDerivAt (fun t => coordinateTurn p t w) (coordinateSpeed p w) 0 := by
  rw [coordinateSpeed_read]
  by_cases h : p.1 = p.2
  · rw [h,sub_self]
    simp only [turn_read,h,planeMove_diag]
    exact hasDerivAt_const (0:ℝ) w
  simp only [turn_read,planeMove_expand h]
  have c := (Real.hasDerivAt_cos 0).sub_const 1
  have s := Real.hasDerivAt_sin 0
  have a := ((c.mul_const (w p.1)).add (s.mul_const (w p.2))).smul_const (euclidAxis p.1)
  have b := ((c.mul_const (w p.2)).sub (s.mul_const (w p.1))).smul_const (euclidAxis p.2)
  simpa [sub_eq_add_neg] using ((hasDerivAt_const (0:ℝ) w).add a).add b

#print axioms XuGap.coordinateSpeed_read
#print axioms XuGap.turn_deriv

end XuGap
