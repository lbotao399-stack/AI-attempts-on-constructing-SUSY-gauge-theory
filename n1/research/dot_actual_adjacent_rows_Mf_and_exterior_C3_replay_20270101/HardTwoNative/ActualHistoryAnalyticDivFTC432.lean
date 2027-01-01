import ActualAnalyticLaurentLiftContour432
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Literal removable analytic division from actual C3 double
exterior lift. Exact line FTC for actual histMomentumPartial,
actual denominator exponential, and q*Div subtraction, including
p_i=0. This is a local analytic receipt, not full exterior closure
or positive contour. Source-only before replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set

/-- Exact numerator of actual histAnalyticDiv multiplied by the
actual struck complex coordinate equals endpoint subtraction. -/
theorem actualHistAnalyticDivNumeratorFTC432 (f:HistMomentum→ℂ)
    (p:HistMomentum)(i:Fin 4)
    (hd:∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>f (Function.update p i z)) ((t:ℂ)*p i))
    (hc:ContinuousOn (fun t:ℝ=>histMomentumPartial f i (histMomentumLine p i t)) (uIcc 0 1)):
    (∫t in (0:ℝ)..1,histMomentumPartial f i (histMomentumLine p i t))*p i=
      f p-f (Function.update p i 0):=by
  let G:ℂ→ℂ:=fun z=>f (Function.update p i z)
  have hder (t:ℝ)(ht:t∈uIcc (0:ℝ) 1):HasDerivAt
      (fun x:ℝ=>G ((x:ℂ)*p i))
      (histMomentumPartial f i (histMomentumLine p i t)*p i) t:=by
    have h0:=((hd t ht).hasDerivAt.comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).mul_const (p i))).comp_ofReal
    have hsame:Function.update (histMomentumLine p i t) i = Function.update p i:=by
      funext z
      funext j
      by_cases h:j=i <;> simp [histMomentumLine,h]
    simpa [G,histMomentumPartial,histMomentumLine,hsame] using h0
  have hi:IntervalIntegrable (fun t:ℝ=>histMomentumPartial f i (histMomentumLine p i t)*p i)
      volume 0 1:=(hc.mul continuousOn_const).intervalIntegrable
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  rw [intervalIntegral.integral_mul_const] at hftc
  simpa [G,Function.update_eq_self] using hftc

/-- Exact denominator exponential line FTC. No divide by p_i here. -/
theorem actualHistAnalyticDivDenominatorFTC432 (ε:ℤ)(p:HistMomentum)(i:Fin 4):
    ((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i)))*p i=
      Complex.exp ((ε:ℂ)*Complex.I*p i)-1:=by
  let a:ℂ:=(ε:ℂ)*Complex.I*p i
  have hd (t:ℝ)(ht:t∈uIcc (0:ℝ) 1):HasDerivAt
      (fun x:ℝ=>Complex.exp (a*(x:ℂ)))
      (a*Complex.exp (a*(t:ℂ))) t:=by
    have hl:HasDerivAt (fun z:ℂ=>a*z) a (t:ℂ):=by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul a)
    have hh:=((Complex.hasDerivAt_exp (a*(t:ℂ))).comp (t:ℂ) hl).comp_ofReal
    simpa only [Function.comp_apply,mul_comm (Complex.exp (a*(t:ℂ))) a] using hh
  have hc:Continuous (fun t:ℝ=>a*Complex.exp (a*(t:ℂ))):=by fun_prop
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero] at hftc
  have he:(fun t:ℝ=>Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))=
      fun t:ℝ=>Complex.exp (a*(t:ℂ)):=by funext t; congr 1; unfold a; ring
  rw [he]
  calc
    _=a*(∫t in (0:ℝ)..1,Complex.exp (a*(t:ℂ))) :=by unfold a; ring
    _=Complex.exp a-1:=hftc
    _=_:=rfl

/-- Actual removable division reproduces the literal subtraction.
The denominator nonzero is the genuine finite exponential average
on the admitted coordinate strip; at p_i=0 both sides are zero. -/
theorem actualHistAnalyticDivContract432 (ε:ℤ)(f:HistMomentum→ℂ)
    (p:HistMomentum)(i:Fin 4)
    (hd:∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>f (Function.update p i z)) ((t:ℂ)*p i))
    (hc:ContinuousOn (fun t:ℝ=>histMomentumPartial f i (histMomentumLine p i t)) (uIcc 0 1))
    (hn:((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i)))≠0):
    (Complex.exp ((ε:ℂ)*Complex.I*p i)-1)*histAnalyticDiv ε i f p=
      f p-f (Function.update p i 0):=by
  rw [←actualHistAnalyticDivDenominatorFTC432 ε p i]
  unfold histAnalyticDiv
  rw [←actualHistAnalyticDivNumeratorFTC432 f p i hd hc]
  let d:ℂ:=(ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))
  let a:ℂ:=∫t in (0:ℝ)..1,histMomentumPartial f i (histMomentumLine p i t)
  have hd0:d≠0:=hn
  change (d*p i)*(a/d)=a*p i
  field_simp [hd0] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivContract432
