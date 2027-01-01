import ActualHistoryFilterProbabilityPrice432
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Literal complex q multiplier: lower bounds use the real
sine and do not lose the small scaled imaginary cancellation.
This is an exact native norm-square identity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualHistQNormSquare432 (p:HistMomentum)(i:Fin 4):
    ‖histQ p i‖^2=(Real.exp (-(p i).im)-1)^2+
      4*Real.exp (-(p i).im)*Real.sin ((p i).re/2)^2:=by
  let x:ℝ:=(p i).re
  let y:ℝ:=(p i).im
  have hcos:Real.cos x=1-2*Real.sin (x/2)^2:=by
    calc
      Real.cos x=Real.cos (2*(x/2)):=congrArg Real.cos (by ring)
      _=_:=Real.cos_two_mul_eq_one_sub _
  have htrig:Real.sin x^2+Real.cos x^2=1:=Real.sin_sq_add_cos_sq x
  rw [←Complex.normSq_eq_norm_sq]
  simp only [histQ,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero,Complex.exp_re,Complex.exp_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,←pow_two]
  change (Real.exp (-y)*Real.cos x-1)^2+(Real.exp (-y)*Real.sin x)^2=_
  calc
    _=(Real.exp (-y))^2*(Real.sin x^2+Real.cos x^2)-2*Real.exp (-y)*Real.cos x+1:=by ring
    _=_:=by rw [htrig,hcos]; ring

/-- Complex imaginary part only improves the radial term; this
bound is valid throughout the actual alias cube. -/
theorem actualHistQRealSineLower432 (p:HistMomentum)(i:Fin 4):
    2*Real.exp (-(p i).im/2)*|Real.sin ((p i).re/2)|≤‖histQ p i‖:=by
  have he:Real.exp (-(p i).im/2)^2=Real.exp (-(p i).im):=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hs:0≤2*Real.exp (-(p i).im/2)*|Real.sin ((p i).re/2)|:=by positivity
  have hq:=actualHistQNormSquare432 p i
  have hn:(2*Real.exp (-(p i).im/2)*|Real.sin ((p i).re/2)|)^2≤‖histQ p i‖^2:=by
    rw [mul_pow,mul_pow,he,sq_abs,hq]
    nlinarith [sq_nonneg (Real.exp (-(p i).im)-1)]
  nlinarith [norm_nonneg (histQ p i)]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistQNormSquare432
#print axioms Step17Source.Occupied.HardTwo.actualHistQRealSineLower432
