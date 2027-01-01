import ActualHistoryAnalyticDivJointAnalytic432
import ActualHistoryMomentumPartialAnalytic432
import ActualOldScalarBoxContourRebind432
import ActualHistoryIntegerMomentumPeriod432

/-! Actual local seam preservation of one genuine Laurent
coordinate division. Away from zero use exact removable
quotient and original local seam. At zero use genuine derivative
equality on the open overlapping read, not arbitrary global period. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open Set Filter MeasureTheory
open scoped Topology

theorem actualOldNativeUpdateTranslateOther432(p:HistMomentum)(a axis:Fin 4)(ha:a≠axis)(z:ℂ):
    Function.update (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) a z=
      actualHistoryMomentumTranslate432 (Function.update p a z) (Pi.single axis 1):=by
  funext i
  by_cases hi:i=a
  · subst i
    simp [actualHistoryMomentumTranslate432,Pi.single_apply,ha]
  · simp [actualHistoryMomentumTranslate432,Function.update_of_ne hi]

theorem actualOldNativeUpdateTranslateSameZero432(p:HistMomentum)(a:Fin 4):
    Function.update (actualHistoryMomentumTranslate432 p (Pi.single a 1)) a 0=Function.update p a 0:=by
  funext i
  by_cases hi:i=a
  · subst i;simp
  · simp [actualHistoryMomentumTranslate432,Function.update_of_ne hi,Pi.single_apply,hi]

theorem actualOldNativeDivSeam432(ε:ℤ)(hε:ε=1∨ε= -1)(f:HistMomentum→ℂ)(a:Fin 4)
    (w:ℝ)(hw:0<w)(hwπ:w<Real.pi)
    (hA:AnalyticOnNhd ℂ f (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 f w):
    ActualPhysicalScalarLocalSeam432 (histAnalyticDiv ε a f) w:=by
  let D:=actualHistoryComplexBox432 w
  have hDom:=actualHistoryExteriorPhysicalBoxDomain432 w hw hwπ
  intro p axis hp hq
  let d:ActualHistoryIntShift432:=Pi.single axis 1
  let q:=actualHistoryMomentumTranslate432 p d
  have hqf:f q=f p:=hS p axis hp hq
  have hEval:f (Function.update q a 0)=f (Function.update p a 0):=by
    by_cases ha:a=axis
    · subst axis;rw [actualOldNativeUpdateTranslateSameZero432]
    · have he:=actualOldNativeUpdateTranslateOther432 p a axis ha (0:ℂ)
      rw [he]
      exact hS _ axis (hDom.evaluation p hp a) (he ▸ hDom.evaluation q hq a)
  have hQ:Complex.exp ((ε:ℂ)*Complex.I*q a)-1=Complex.exp ((ε:ℂ)*Complex.I*p a)-1:=by
    have he:Complex.I*((ε:ℂ)*q a)=Complex.I*((ε:ℂ)*p a+(2*Real.pi:ℂ)*((ε*d a:ℤ):ℂ)):=by
      unfold q actualHistoryMomentumTranslate432
      push_cast
      ring
    rw [show (ε:ℂ)*Complex.I*q a=Complex.I*((ε:ℂ)*q a) by ring,he,actualHistoryExpIntegerPeriod432]
    congr 2
    ring
  have hFTC (r:HistMomentum)(hr:r∈D):Complex.exp ((ε:ℂ)*Complex.I*r a)-1=0↔r a=0:=by
    rcases hε with rfl|rfl
    · simpa using actualHistQComplexCoordinateZero432 (r a) (hDom.strip r hr a)
    · have hh:=actualHistQComplexCoordinateZero432 (-(r a)) (by simpa using hDom.strip r hr a)
      simpa using hh
  by_cases hz:p a=0
  · have ha:a≠axis:=by
      intro h
      subst axis
      have hh:=(hq a).1
      simp [actualHistoryMomentumTranslate432,hz,Pi.single_apply,abs_of_nonneg (by positivity:0≤2*Real.pi)] at hh
      linarith
    have hza:q a=0:=by
      change actualHistoryMomentumTranslate432 p (Pi.single axis 1) a=0
      simp [actualHistoryMomentumTranslate432,Pi.single_apply,hz,ha]
    have hEq:(fun z:ℂ=>f (Function.update q a z))=ᶠ[𝓝 (0:ℂ)]
        (fun z:ℂ=>f (Function.update p a z)):=by
      have hP:∀ᶠ z:ℂ in 𝓝 (0:ℂ),Function.update p a z∈D:=
        (actualHistoryUpdateAnalytic432 p a 0).continuousAt.eventually
          (hDom.isOpen.mem_nhds (hDom.evaluation p hp a))
      have hQ':∀ᶠ z:ℂ in 𝓝 (0:ℂ),Function.update q a z∈D:=
        (actualHistoryUpdateAnalytic432 q a 0).continuousAt.eventually
          (hDom.isOpen.mem_nhds (hDom.evaluation q hq a))
      filter_upwards [hP,hQ'] with z hpz hqz
      have he:=actualOldNativeUpdateTranslateOther432 p a axis ha z
      rw [he]
      exact hS _ axis hpz (he ▸ hqz)
    have hPart:histMomentumPartial f a q=histMomentumPartial f a p:=by
      unfold histMomentumPartial
      rw [hz,hza]
      exact hEq.deriv_eq
    have hLineP:∀t:ℝ,histMomentumLine p a t=p:=by
      intro t;unfold histMomentumLine;rw [hz,mul_zero,←hz,Function.update_eq_self]
    have hLineQ:∀t:ℝ,histMomentumLine q a t=q:=by
      intro t;unfold histMomentumLine;rw [hza,mul_zero,←hza,Function.update_eq_self]
    change histAnalyticDiv ε a f q=histAnalyticDiv ε a f p
    unfold histAnalyticDiv
    simp [hLineP,hLineQ,hPart,hz,hza]
  · have hn:Complex.exp ((ε:ℂ)*Complex.I*p a)-1≠0:=fun h=>
      hz ((hFTC p hp).mp h)
    have hpFTC:=actualHistAnalyticDivOnStrip432 ε hε f p a (hDom.strip p hp a)
      (actualHistoryMomentumLineDifferentiable432 D hDom f hA p hp a)
      (actualHistoryMomentumPartialLineContinuous432 D hDom f hA p hp a)
    have hqFTC:=actualHistAnalyticDivOnStrip432 ε hε f q a (hDom.strip q hq a)
      (actualHistoryMomentumLineDifferentiable432 D hDom f hA q hq a)
      (actualHistoryMomentumPartialLineContinuous432 D hDom f hA q hq a)
    rw [hQ,hqf,hEval,←hpFTC] at hqFTC
    exact mul_left_cancel₀ hn hqFTC

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDivSeam432
