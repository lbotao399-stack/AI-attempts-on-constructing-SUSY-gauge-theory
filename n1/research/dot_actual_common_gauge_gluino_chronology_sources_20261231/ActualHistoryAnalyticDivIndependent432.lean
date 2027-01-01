import ActualHistoryAnalyticDivQMul432
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Literal analytic coordinate division commutes with every
other coordinate multiplier, and ignores subtraction of its own
axis-zero evaluated function. These are direct actual derivative/
integral identities, useful for four-axis exterior recurrence.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set

theorem actualHistAnalyticDivOtherQ432 (ε ε':ℤ)(f:HistMomentum→ℂ)
    (p:HistMomentum)(i j:Fin 4)(h:i≠j):
    histAnalyticDiv ε i (histExteriorCoordinateMul432 ε' j f) p=
      histExteriorCoordinate432 ε' j p*histAnalyticDiv ε i f p:=by
  have hpartial (t:ℝ):histMomentumPartial (histExteriorCoordinateMul432 ε' j f) i
      (histMomentumLine p i t)=histExteriorCoordinate432 ε' j p*
        histMomentumPartial f i (histMomentumLine p i t):=by
    unfold histMomentumPartial
    have he:(fun z:ℂ=>histExteriorCoordinateMul432 ε' j f
        (Function.update (histMomentumLine p i t) i z))=
        fun z:ℂ=>histExteriorCoordinate432 ε' j p*f (Function.update (histMomentumLine p i t) i z):=by
      funext z
      simp [histExteriorCoordinateMul432,histExteriorCoordinate432,histMomentumLine,Ne.symm h]
    rw [he,deriv_const_mul_field]
  unfold histAnalyticDiv
  simp_rw [hpartial]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Actual evaluation at axis i=0 is constant in that same coordinate,
so subtraction of an arbitrary such evaluated function has zero
struck derivative; no independent analytic assumption on it. -/
theorem actualHistAnalyticDivSubEval432 (ε:ℤ)(f c:HistMomentum→ℂ)
    (p:HistMomentum)(i:Fin 4):
    histAnalyticDiv ε i (fun q=>f q-c (Function.update q i 0)) p=
      histAnalyticDiv ε i f p:=by
  have hpartial (t:ℝ):histMomentumPartial (fun q=>f q-c (Function.update q i 0)) i
      (histMomentumLine p i t)=histMomentumPartial f i (histMomentumLine p i t):=by
    unfold histMomentumPartial
    have he:(fun z:ℂ=>f (Function.update (histMomentumLine p i t) i z)-
        c (Function.update (Function.update (histMomentumLine p i t) i z) i 0))=
        fun z:ℂ=>f (Function.update (histMomentumLine p i t) i z)-c (Function.update p i 0):=by
      funext z
      simp [histMomentumLine,Function.update_idem]
    rw [he,deriv_sub_const]
  unfold histAnalyticDiv
  simp_rw [hpartial]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivOtherQ432
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivSubEval432
