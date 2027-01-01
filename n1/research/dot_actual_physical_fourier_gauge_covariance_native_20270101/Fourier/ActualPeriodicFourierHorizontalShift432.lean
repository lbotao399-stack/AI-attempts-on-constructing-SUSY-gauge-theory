import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace Step17Source.Occupied.Marked
open Set Complex MeasureTheory
open scoped Interval Topology

/-- Exact Cauchy-Goursat rectangle cancellation for one physical
Fourier momentum axis. No restriction to positive imaginary
shift: y0,y1 are genuine signed contour heights. -/
theorem actualPeriodicFourierHorizontalShift432 (f:ℂ→ℂ)
    (a b y0 y1:ℝ)
    (hDiff:DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc y0 y1))
    (hSide:∀y∈uIcc y0 y1,f ((b:ℂ)+(y:ℂ)*Complex.I)=f ((a:ℂ)+(y:ℂ)*Complex.I)):
    (∫ x:ℝ in a..b,f ((x:ℂ)+(y0:ℂ)*Complex.I))=
      ∫ x:ℝ in a..b,f ((x:ℂ)+(y1:ℂ)*Complex.I):=by
  have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f ⟨a,y0⟩ ⟨b,y1⟩ hDiff
  change (∫ x:ℝ in a..b,f ((x:ℂ)+(y0:ℂ)*Complex.I))-
      (∫ x:ℝ in a..b,f ((x:ℂ)+(y1:ℂ)*Complex.I))+
      Complex.I • (∫ y:ℝ in y0..y1,f ((b:ℂ)+(y:ℂ)*Complex.I))-
      Complex.I • (∫ y:ℝ in y0..y1,f ((a:ℂ)+(y:ℂ)*Complex.I))=0 at h
  have he:(∫ y:ℝ in y0..y1,f ((b:ℂ)+(y:ℂ)*Complex.I))=
      ∫ y:ℝ in y0..y1,f ((a:ℂ)+(y:ℂ)*Complex.I):=
    intervalIntegral.integral_congr hSide
  rw [he,add_sub_cancel_right,sub_eq_zero] at h
  exact h

/-- Integer Fourier monomial is genuinely periodic by the
physical momentum period 2π, including all lifted integers. -/
theorem actualFourierIntegerPhasePeriod432 (n:ℤ)(z:ℂ):
    Complex.exp (-Complex.I*(n:ℂ)*(z+(2*Real.pi:ℂ)))=
      Complex.exp (-Complex.I*(n:ℂ)*z):=by
  rw [mul_add,Complex.exp_add]
  have h:-Complex.I*(n:ℂ)*(2*Real.pi:ℂ)=
      ((-n:ℤ):ℂ)*(2*Real.pi*Complex.I):=by push_cast; ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Original actual Fourier slice: coefficient mode n and
periodic analytic scalar symbol, rectangle shift with horizontal
endpoints -π,π. hDiff is the true symbol's complex slice
differentiability on the entire closed rectangle. -/
theorem actualPeriodicFourierModeShift432
    (F:ℂ→ℂ)(n:ℤ)(y0 y1:ℝ)
    (hDiff:DifferentiableOn ℂ F (uIcc (-Real.pi) Real.pi ×ℂ uIcc y0 y1))
    (hper:∀y∈uIcc y0 y1,
      F (((-Real.pi:ℝ):ℂ)+(y:ℂ)*Complex.I+(2*Real.pi:ℂ))=
      F (((-Real.pi:ℝ):ℂ)+(y:ℂ)*Complex.I)):
    (∫ x:ℝ in -Real.pi..Real.pi,
      Complex.exp (-Complex.I*(n:ℂ)*((x:ℂ)+(y0:ℂ)*Complex.I))*
        F ((x:ℂ)+(y0:ℂ)*Complex.I))=
      ∫ x:ℝ in -Real.pi..Real.pi,
        Complex.exp (-Complex.I*(n:ℂ)*((x:ℂ)+(y1:ℂ)*Complex.I))*
          F ((x:ℂ)+(y1:ℂ)*Complex.I):=by
  apply actualPeriodicFourierHorizontalShift432 (fun z=>Complex.exp (-Complex.I*(n:ℂ)*z)*F z) (-Real.pi) Real.pi y0 y1
  · exact ((Complex.differentiable_exp.comp
      ((differentiable_const (-Complex.I*(n:ℂ))).mul differentiable_id)).differentiableOn).mul hDiff
  · intro y hy
    have h:(Real.pi:ℂ)+(y:ℂ)*Complex.I=
        ((-Real.pi:ℝ):ℂ)+(y:ℂ)*Complex.I+(2*Real.pi:ℂ):=by
      push_cast
      ring
    rw [h,actualFourierIntegerPhasePeriod432,hper y hy]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPeriodicFourierHorizontalShift432
#print axioms Step17Source.Occupied.Marked.actualFourierIntegerPhasePeriod432
#print axioms Step17Source.Occupied.Marked.actualPeriodicFourierModeShift432
