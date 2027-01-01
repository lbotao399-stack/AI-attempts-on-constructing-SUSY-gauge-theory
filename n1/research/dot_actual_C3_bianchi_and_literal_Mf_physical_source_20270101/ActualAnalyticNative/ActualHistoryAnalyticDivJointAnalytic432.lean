import ActualHistoryDivSegmentAnalytic432
import ActualHistoryExteriorLiftAnalyticLineReceipts432

/-! Actual histAnalyticDiv preserves JOINT complex analyticity on
its genuine open local box. At p_i≠0 use the exact FTC quotient in
a local neighborhood; at p_i=0 integrate entire formal multilinear
series about the SAME center of all physical segment maps. No
one-variable holomorphic shortcut or global principal split.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set Filter
open scoped Topology

theorem actualHistoryZeroCoordinateEvalAnalytic432 (a:Fin 4)(p:HistMomentum):
    AnalyticAt ℂ (fun q:HistMomentum=>Function.update q a 0) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases h:i=a
  · subst i
    simpa only [Function.update_self] using
      (show AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p from analyticAt_const)
  · simpa only [Function.update_of_ne h] using actualHistCoordAnalyticAt432 i p

/-- Exact numerator and denominator analytic at struck coordinate
zero, by integrated actual formal multilinear series. -/
theorem actualHistoryAnalyticDivAtZero432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (f:HistMomentum→ℂ)(hf:AnalyticOnNhd ℂ f D)(a:Fin 4)(p:HistMomentum)
    (hp:p∈D)(hz:p a=0):AnalyticAt ℂ (histAnalyticDiv ε a f) p:=by
  have hpartial:=actualHistoryMomentumPartialAnalytic432 D hDom.isOpen f hf a p hp
  have hnum:=actualHistorySegmentIntegralAnalyticAtZero432 (histMomentumPartial f a) p a hz hpartial
  let g:HistMomentum→ℂ:=fun q=>Complex.exp ((ε:ℂ)*Complex.I*q a)
  have hg:AnalyticAt ℂ g p:=
    (analyticAt_const.mul (actualHistCoordAnalyticAt432 a p)).cexp'
  have hseg:=actualHistorySegmentIntegralAnalyticAtZero432 g p a hz hg
  have he:(fun q:HistMomentum=>(ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,
      Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*q a)))=
      fun q=>(ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,g (histMomentumLine q a t)):=by
    funext q
    simp [g,histMomentumLine,mul_assoc]
  have hden:AnalyticAt ℂ (fun q:HistMomentum=>(ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,
      Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*q a))) p:=by
    rw [he]
    exact analyticAt_const.mul hseg
  have hn:=actualHistAnalyticDivDenominatorNonzero432 ε hε p a (hDom.strip p hp a)
  exact hnum.div hden hn

/-- Full actual analytic Div preservation: the quotient away from
zero uses true local source equality and actual compact line data;
zero is handled by joint power series, not a pole convention. -/
theorem actualHistoryAnalyticDivJointAnalytic432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (f:HistMomentum→ℂ)(hf:AnalyticOnNhd ℂ f D)(a:Fin 4):
    AnalyticOnNhd ℂ (histAnalyticDiv ε a f) D:=by
  intro p hp
  by_cases hz:p a=0
  · exact actualHistoryAnalyticDivAtZero432 ε hε D hDom f hf a p hp hz
  · have hq:histExteriorCoordinate432 ε a p≠0:=by
      unfold histExteriorCoordinate432
      rw [←actualHistAnalyticDivDenominatorFTC432 ε p a]
      exact mul_ne_zero (actualHistAnalyticDivDenominatorNonzero432 ε hε p a (hDom.strip p hp a)) hz
    have hev:AnalyticAt ℂ (fun q:HistMomentum=>f (Function.update q a 0)) p:=
      AnalyticAt.comp (g:=f) (f:=fun q:HistMomentum=>Function.update q a 0) (hf _ (hDom.evaluation p hp a)) (actualHistoryZeroCoordinateEvalAnalytic432 a p)
    have ha:AnalyticAt ℂ (fun q=> (f q-f (Function.update q a 0))/histExteriorCoordinate432 ε a q) p:=
      ((hf p hp).sub hev).div (actualHistoryExteriorCoordinateAnalytic432 ε a D p hp) hq
    let V: Set HistMomentum:={q|histExteriorCoordinate432 ε a q≠0}
    have hv:V∈𝓝 p:=by
      have hcont:Continuous (histExteriorCoordinate432 ε a):=by unfold histExteriorCoordinate432; fun_prop
      exact (isOpen_ne.preimage hcont).mem_nhds hq
    apply ha.congr
    filter_upwards [hDom.isOpen.mem_nhds hp,hv] with q hqD hqV
    have hc:=actualHistAnalyticDivOnStrip432 ε hε f q a (hDom.strip q hqD a)
      (actualHistoryMomentumLineDifferentiable432 D hDom f hf q hqD a)
      (actualHistoryMomentumPartialLineContinuous432 D hDom f hf q hqD a)
    change (f q-f (Function.update q a 0))/histExteriorCoordinate432 ε a q=
      histAnalyticDiv ε a f q
    symm
    apply (eq_div_iff hqV).mpr
    change histAnalyticDiv ε a f q*(Complex.exp ((ε:ℂ)*Complex.I*q a)-1)=_
    rw [mul_comm,hc]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryAnalyticDivJointAnalytic432
