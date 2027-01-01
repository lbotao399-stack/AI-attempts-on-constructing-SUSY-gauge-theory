import ActualHistoryAnalyticDivFiniteLinearity432

/-! Exact local analytic Div congruence. Shared-p physical symbols
are only equal on the admitted local box, not globally on all complex
momenta; a genuine open neighborhood of each line point suffices
for equality of actual partial derivatives and interval integrals. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set Filter
open scoped Topology

theorem actualHistAnalyticDivLocalCongr432 (ε:ℤ)(f g:HistMomentum→ℂ)
    (p:HistMomentum)(a:Fin 4)
    (h:∀t∈uIcc (0:ℝ) 1,(fun z:ℂ=>f (Function.update p a z)) =ᶠ[𝓝 ((t:ℂ)*p a)]
      (fun z:ℂ=>g (Function.update p a z))):
    histAnalyticDiv ε a f p=histAnalyticDiv ε a g p:=by
  have hpart (t:ℝ)(ht:t∈uIcc (0:ℝ) 1):
      histMomentumPartial f a (histMomentumLine p a t)=
      histMomentumPartial g a (histMomentumLine p a t):=by
    have h1:Function.update (histMomentumLine p a t) a = Function.update p a:=by
      funext z
      funext j
      by_cases h:j=a <;> simp [histMomentumLine,h]
    unfold histMomentumPartial
    rw [h1]
    simpa [histMomentumLine] using (h t ht).deriv_eq
  unfold histAnalyticDiv
  rw [intervalIntegral.integral_congr hpart]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivLocalCongr432
