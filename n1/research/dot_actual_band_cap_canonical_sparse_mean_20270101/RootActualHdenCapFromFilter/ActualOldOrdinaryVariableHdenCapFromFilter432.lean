import ActualOldOrdinaryVariableHdenUniformCap432
import ActualOldOrdinaryPrincipalWilsonUniform432
import ActualOldOrdinarySpinNonprincipalUniform432
import Mathlib.Analysis.Real.Pi.Bounds
/-! Same actual variable Hden/Num cap populated by literal original
principal D,d,A,W and nonprincipal u. Constants depend only on
current J and chosen strip width, not cumulative width, history
depth or finer period. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryVariableHdenCapFromFilter432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))(hm:1≤s.J-1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    let C:=Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))
    let BU:=C^2*(32/(actualOldOrdinaryWilsonConeC432*Real.pi))*
          (∑' z:ℤ,actualHistIntegerWeight432 z)^4
    ‖actualOldOrdinaryVariableSpinHden432 (s::tail) p‖≤
      7008*(1+4*BU^2)+8*C^2*8*BU+C^4*7010 ∧
    ∀i,‖actualOldOrdinaryVariableSpinNum432 (s::tail) p i‖≤7008*BU+C^2*8:=by
  let steps:=s::tail
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 steps
  let c:=histPrincipalAlias M hM
  let C:=Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))
  let BU:=C^2*(32/(actualOldOrdinaryWilsonConeC432*Real.pi))*
          (∑' z:ℤ,actualHistIntegerWeight432 z)^4
  have hF:=actualOldOrdinarySpinFilterUniform432 s tail hAd p c η hη hx hy
  have hc:actualHistAliasWeight432 M (s.J-1) c=1:=by
    unfold actualHistAliasWeight432
    simp [c,actualHistAliasRealOffset432,actualHistAliasOffset432,histPrincipalAlias]
  rw [hc,mul_one,histAliasPrincipalMomentum M hM p] at hF
  have hA:‖actualOldOrdinarySpinPrincipalALiteral432 steps p‖≤C^2:=by
    unfold actualOldOrdinarySpinPrincipalALiteral432
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hu(i:Fin 4):‖actualOldOrdinarySpinNonprincipalLiteral432 steps p i‖≤BU:=
    actualOldOrdinarySpinNonprincipalUniform432 s tail hAd hm p i η hη hη1 hηκ hx hy
  have hBU0:0≤BU:=(norm_nonneg _).trans (hu 0)
  have hP:=actualOldOrdinaryPrincipalWilsonUniform432 steps p
    (fun i=>(hx i).trans (by linarith [Real.pi_lt_d2])) (fun i=>(hy i).trans (by linarith))
  have h:=actualOldOrdinaryVariableHdenUniformCap432 steps p 7008 (C^2) 7010 BU 8
    (by norm_num) (sq_nonneg C) hBU0 (by norm_num) hP.1 hA hP.2.2 hu hP.2.1
  exact ⟨h.1.trans_eq (by ring),h.2⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableHdenCapFromFilter432
