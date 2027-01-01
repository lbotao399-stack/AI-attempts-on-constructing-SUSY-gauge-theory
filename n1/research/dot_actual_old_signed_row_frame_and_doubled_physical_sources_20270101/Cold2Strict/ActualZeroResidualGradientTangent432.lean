import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Elementary zero-residual square differentiation, used only
inside the actual complete pair chord objective. The unknown
second derivative of the residual is multiplied by zero at flat. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]

theorem actualZeroResidualSquareGradientRead432
    (r:E→ℝ)(z e:E)(h:DifferentiableAt ℝ r z):
    fderiv ℝ (fun z'=>r z' ^ 2) z e=2*r z*(fderiv ℝ r z e):=by
  have hd:=h.hasFDerivAt.mul h.hasFDerivAt
  have he:=congrArg (fun f:E→L[ℝ] ℝ=>f e) hd.fderiv
  have heq : r * r = (fun z'=>r z' ^ 2) := by funext z'; simp [pow_two]
  rw [heq] at he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at he
  rw [he]
  ring

theorem actualZeroResidualGradientTangent432
    (r:ℝ→E→ℝ)(z:ℝ→E)(e:E)
    (hr:∀t,DifferentiableAt ℝ (r t) (z t))
    (h0:r 0 (z 0)=0)
    (v:ℝ)(hv:HasDerivAt (fun t=>r t (z t)) v 0)
    (hd:DifferentiableAt ℝ (fun t=>fderiv ℝ (r t) (z t) e) 0):
    HasDerivAt (fun t=>fderiv ℝ (fun z'=>r t z'^2) (z t) e)
      (2*v*(fderiv ℝ (r 0) (z 0) e)) 0:=by
  have h:= (hv.const_mul 2).mul hd.hasDerivAt
  simp_rw [actualZeroResidualSquareGradientRead432 _ _ _ (hr _)]
  have hh : ((fun y => 2 * r y (z y)) * fun t => fderiv ℝ (r t) (z t) e) =
      (fun t=>2*r t (z t)*fderiv ℝ (r t) (z t) e) := rfl
  rw [hh] at h
  simpa [h0] using h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualZeroResidualGradientTangent432
