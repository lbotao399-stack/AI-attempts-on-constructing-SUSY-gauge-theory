import ActualOldOrdinaryVariableBandAnalyticFromCone432
import ActualOldOrdinaryVariableBandRealCone432
import ActualOldOrdinaryVariableBandOrigin432
import ActualOldOrdinaryVariableHdenCapFromFilter432
import ActualOldOrdinaryBandStripNonzero432
/-! Same original Hden: one complex width and positive lower bound per
current order J, independent of all admitted finer histories and
volumes. No assumption about a totalized full augmented Gram inverse.
The actual regular source may consume these guards subsequently. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHdenUniformStripActual432(J:ℕ):
    ∃η δ:ℝ,0<η ∧ 0<δ ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
        ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→
        (∀a∈s::tail,a.L%2=1)→
        ∀p∈actualHistoryComplexBox432 η,δ≤‖actualOldOrdinaryVariableSpinHden432 (s::tail) p‖:=by
  let κ:=actualOldOrdinaryWilsonConeκ432
  let w:ℝ:=min (Real.pi/2) (min (1/40000) (κ*Real.pi/16))
  let C:=Real.exp (4*w)*(Real.exp w*actualHistAliasLineConstant432 w)^(4*(J-1))
  let BU:=C^2*(32/(actualOldOrdinaryWilsonConeC432*Real.pi))*(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let B:=7008*(1+4*BU^2)+8*C^2*8*BU+C^4*7010
  let c:=2/(3*Real.pi)^2
  let R:=min (w/4) (w/(8*(1+B)))
  let d:=min 1 (c*R^2)
  let η:=min (w/4) (d*w/(8*(1+B)))
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hw:0<w:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hwπ:w≤Real.pi/2:=min_le_left _ _
  have hw1:w≤1/40000:=(min_le_right _ _).trans (min_le_left _ _)
  have hwκ:w≤κ*Real.pi/16:=(min_le_right _ _).trans (min_le_right _ _)
  have hB:0≤B:=by dsimp [B,BU,actualOldOrdinaryWilsonConeC432];positivity
  have hc:0<c:=by dsimp [c];positivity
  have hR:0<R:=lt_min (by positivity) (by positivity)
  have hd:0<d:=lt_min (by norm_num) (by positivity)
  have hη:0<η:=lt_min (by positivity) (by positivity)
  refine ⟨η,d/2,hη,by positivity,?_⟩
  intro s tail hJ hAd hm hodd
  let steps:=s::tail
  have hWidth:actualOldOrdinarySpinWidthLiteral432 steps%2=1:=by
    rw [←actualOldOrdinarySpinRosterWidth432 steps]
    exact (actualOldOrdinarySpinRosterExact432 steps hAd).1
  have hanalytic:DifferentiableOn ℂ (actualOldOrdinaryVariableSpinHden432 steps) (actualHistoryComplexBox432 w):=by
    intro p hp
    have hx:∀i,|(p i).re|≤3*Real.pi/2:=fun i=>by
      have h:|(p i).re|<Real.pi+w:=(hp i).1
      linarith
    have hy:∀i,|(p i).im|≤w:=fun i=>(hp i).2.le
    exact (actualOldOrdinaryVariableHdenAnalyticFromCone432 steps hWidth p w hw.le
      (by linarith) (by dsimp [κ] at hwκ;linarith) hx hy).differentiableWithinAt
  have hcap:∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryVariableSpinHden432 steps p‖≤B:=by
    intro p hp
    have hx:∀i,|(p i).re|≤3*Real.pi/2:=fun i=>by
      have h:|(p i).re|<Real.pi+w:=(hp i).1
      linarith
    have hy:∀i,|(p i).im|≤w:=fun i=>(hp i).2.le
    have h0:= (actualOldOrdinaryVariableHdenCapFromFilter432 s tail hAd hm p w hw.le
      (by linarith) (by dsimp [κ] at hwκ;linarith) hx hy).1
    simpa only [B,BU,C,hJ] using h0
  have hreal:∀x:Fin 4→ℝ,(∀i,|x i|≤Real.pi+w/2)→
      c*‖actualHistoryRealEmbed432 x‖^2≤‖actualOldOrdinaryVariableSpinHden432 steps (actualHistoryRealEmbed432 x)‖:=by
    intro x hx
    exact actualOldOrdinaryVariableBandRealCone432 steps hodd x (fun i=>by linarith [hx i])
  exact (actualOldOrdinaryBandStripUniformLowerExplicit432
    (actualOldOrdinaryVariableSpinHden432 steps) w B c hw hB hc hanalytic hcap
    (actualOldOrdinaryVariableBandDenOrigin432 steps) hreal).2.2.2
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryHdenUniformStripActual432
