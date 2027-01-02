import ActualOldOrdinaryProjectionAnalyticFromCone432
import ActualOldOrdinaryProjectionEntryCap432
import ActualOldOrdinaryHdenUniformStripActual432
import ActualOldOrdinaryVariableHdenCapFromFilter432
/-! Actual literal regular occupied projection: uniform entrywise
holomorphic bounded strip for every admitted history at fixed J.
A common strip is shrunk only by actual cone constants and the
proved Hden width. No bare principal inverse or augmented Gram
assumption; this is the regular H projection consumed by Eq(6). -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryProjectionUniformStrip432(J:ℕ):
    ∃η B:ℝ,0<η ∧ 0<B ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀i j:Fin 4,
        DifferentiableOn ℂ (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j)
          (actualHistoryComplexBox432 η) ∧
        ∀p∈actualHistoryComplexBox432 η,‖actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j‖≤B:=by
  obtain ⟨η0,δ,hη0,hδ,hLower⟩:=actualOldOrdinaryHdenUniformStripActual432 J
  let κ:=actualOldOrdinaryWilsonConeκ432
  let w:ℝ:=min (Real.pi/2) (min (1/40000) (κ*Real.pi/16))
  let η:=min η0 w
  let C:=Real.exp (4*w)*(Real.exp w*actualHistAliasLineConstant432 w)^(4*(J-1))
  let BU:=C^2*(32/(actualOldOrdinaryWilsonConeC432*Real.pi))*(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let F:=7008/δ
  let W:=(7008*BU+C^2*8)/δ
  let B:=(1+4*(2*F+1+8*W))/2
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hw:0<w:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hwπ:w≤Real.pi/2:=min_le_left _ _
  have hw1:w≤1/40000:=(min_le_right _ _).trans (min_le_left _ _)
  have hwκ:w≤κ*Real.pi/16:=(min_le_right _ _).trans (min_le_right _ _)
  have hη:0<η:=lt_min hη0 hw
  have hη0':η≤η0:=min_le_left _ _
  have hηw:η≤w:=min_le_right _ _
  have hB:0<B:=by dsimp [B,F,W,BU,actualOldOrdinaryWilsonConeC432];positivity
  refine ⟨η,B,hη,hB,?_⟩
  intro s tail hJ hAd hm hodd i j
  let steps:=s::tail
  have hWidth:actualOldOrdinarySpinWidthLiteral432 steps%2=1:=by
    rw [←actualOldOrdinarySpinRosterWidth432 steps]
    exact (actualOldOrdinarySpinRosterExact432 steps hAd).1
  have hguard(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 η):
      δ≤‖actualOldOrdinaryVariableSpinHden432 steps p‖:=by
    apply hLower s tail hJ hAd hm hodd p
    intro k
    exact ⟨lt_of_lt_of_le (hp k).1 (by linarith),lt_of_lt_of_le (hp k).2 hη0'⟩
  have hx(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 η)(k:Fin 4):|(p k).re|≤3*Real.pi/2:=by
    have u:|(p k).re|<Real.pi+η:=(hp k).1
    linarith
  have hy(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 η)(k:Fin 4):|(p k).im|≤w:=(hp k).2.le.trans hηw
  refine ⟨?_,?_⟩
  · intro p hp
    have hn:actualOldOrdinaryVariableSpinHden432 steps p≠0:=norm_pos_iff.mp (lt_of_lt_of_le hδ (hguard p hp))
    exact (actualOldOrdinaryProjectionCoordinatesAnalytic432 steps hWidth p w hw.le
      (by linarith) (by dsimp [κ] at hwκ;linarith) (hx p hp) (hy p hp) hn i j).differentiableWithinAt
  · intro p hp
    have hD:= (actualOldOrdinaryPrincipalWilsonUniform432 steps p
      (fun k=>(hx p hp k).trans (by linarith [Real.pi_lt_d2]))
      (fun k=>(hy p hp k).trans (by linarith))).1
    have hnum:= (actualOldOrdinaryVariableHdenCapFromFilter432 s tail hAd hm p w hw.le
      (by linarith) (by dsimp [κ] at hwκ;linarith) (hx p hp) (hy p hp)).2
    have hH:0<‖actualOldOrdinaryVariableSpinHden432 steps p‖:=lt_of_lt_of_le hδ (hguard p hp)
    have hF:‖actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p‖≤F:=by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right hD hH.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hδ (hguard p hp))
    have hW(k:Fin 4):‖actualOldOrdinaryVariableSpinNum432 steps p k/actualOldOrdinaryVariableSpinHden432 steps p‖≤W:=by
      have hk:‖actualOldOrdinaryVariableSpinNum432 steps p k‖≤7008*BU+C^2*8:=by
        simpa only [BU,C,hJ] using hnum k
      rw [norm_div]
      exact (div_le_div_of_nonneg_right hk hH.le).trans
        (div_le_div_of_nonneg_left (by dsimp [BU,actualOldOrdinaryWilsonConeC432];positivity) hδ (hguard p hp))
    exact actualOldOrdinaryPaperProjectionEntryCap432 _ _ F W hF hW i j
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryProjectionUniformStrip432
