import ActualHistoryAnalyticDivSafe432

/-! Actual analytic division of a literal struck-coordinate multiple.
This is the other Koszul homotopy identity Div(q f)=f, including
p_i=0 via the true actual derivative, not quotient 0/0. Source-only. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set

def histExteriorCoordinate432 (ε:ℤ)(i:Fin 4)(p:HistMomentum):ℂ:=
  Complex.exp ((ε:ℂ)*Complex.I*p i)-1

def histExteriorCoordinateMul432 (ε:ℤ)(i:Fin 4)(f:HistMomentum→ℂ)(p:HistMomentum):ℂ:=
  histExteriorCoordinate432 ε i p*f p

theorem actualHistAnalyticDivQMul432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (f:HistMomentum→ℂ)(p:HistMomentum)(i:Fin 4)(hp:|(p i).re|<2*Real.pi)
    (hd:∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>f (Function.update p i z)) ((t:ℂ)*p i))
    (hc:ContinuousOn (fun t:ℝ=>histMomentumPartial (histExteriorCoordinateMul432 ε i f) i
      (histMomentumLine p i t)) (uIcc 0 1)):
    histAnalyticDiv ε i (histExteriorCoordinateMul432 ε i f) p=f p:=by
  let a:ℂ:=(ε:ℂ)*Complex.I
  have ha:a≠0:=by rcases hε with rfl|rfl <;> simp [a,Complex.I_ne_zero]
  have hden:=actualHistAnalyticDivDenominatorNonzero432 ε hε p i hp
  let F:=histExteriorCoordinateMul432 ε i f
  by_cases hz:p i=0
  · have hp0:Function.update p i 0=p:=by simp [←hz,Function.update_eq_self]
    have hD0:DifferentiableAt ℂ (fun z:ℂ=>f (Function.update p i z)) 0:=by
      simpa [hz] using hd 0 (by simp)
    have hq:HasDerivAt (fun z:ℂ=>Complex.exp (a*z)-1) a 0:=by
      have h:=((Complex.hasDerivAt_exp (a*(0:ℂ))).comp (0:ℂ)
        ((hasDerivAt_id (0:ℂ)).const_mul a)).sub_const (1:ℂ)
      simpa [mul_comm] using h
    have hProd:HasDerivAt (fun z:ℂ=>F (Function.update p i z)) (a*f p) 0:=by
      have h:=hq.mul hD0.hasDerivAt
      convert h using 1 <;> first | rfl | simp [F,histExteriorCoordinateMul432,histExteriorCoordinate432,a,hp0,Pi.mul_apply]
      all_goals (funext z; rfl)
    have hpartial (t:ℝ):histMomentumPartial F i (histMomentumLine p i t)=a*f p:=by
      have hl:histMomentumLine p i t=p:=by simp [histMomentumLine,hz,hp0]
      rw [hl]
      unfold histMomentumPartial
      rw [hz]
      exact hProd.deriv
    change histAnalyticDiv ε i F p=f p
    unfold histAnalyticDiv
    simp_rw [hpartial,hz,mul_zero,Complex.exp_zero]
    simp [a,ha]
  · have hq:histExteriorCoordinate432 ε i p≠0:=by
      unfold histExteriorCoordinate432
      rw [←actualHistAnalyticDivDenominatorFTC432 ε p i]
      exact mul_ne_zero hden hz
    have hdF (t:ℝ)(ht:t∈uIcc (0:ℝ) 1):DifferentiableAt ℂ
        (fun z:ℂ=>F (Function.update p i z)) ((t:ℂ)*p i):=by
      have he:DifferentiableAt ℂ (fun z:ℂ=>Complex.exp (a*z)-1) ((t:ℂ)*p i):=by fun_prop
      convert he.mul (hd t ht) using 1 <;> first | rfl | simp [F,histExteriorCoordinateMul432,histExteriorCoordinate432,a,Pi.mul_apply]
      all_goals (funext z; rfl)
    have h:=actualHistAnalyticDivOnStrip432 ε hε F p i hp hdF hc
    change histExteriorCoordinate432 ε i p*histAnalyticDiv ε i F p=
      F p-F (Function.update p i 0) at h
    have h0:F (Function.update p i 0)=0:=by
      simp [F,histExteriorCoordinateMul432,histExteriorCoordinate432]
    rw [h0,sub_zero] at h
    change histExteriorCoordinate432 ε i p*histAnalyticDiv ε i F p=
      histExteriorCoordinate432 ε i p*f p at h
    exact mul_left_cancel₀ hq h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivQMul432
