import ActualOldOrdinaryVariableProjectionRealLaws432
import ActualOldOrdinaryVariableBandRealCone432
import ActualOldOrdinaryAliasReflection432
/-! Actual original variable projection laws at every nonzero real
point of the enlarged centered cube. Both required denominator
nonzeros follow the actual same band real lower. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryRealPuncturedDen432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(x:Fin 4→ℝ)(hx:∀i,|x i|≤3*Real.pi/2)(h0:x≠0):
    actualOldOrdinarySpinPrincipalDLiteral432 steps (actualHistoryRealEmbed432 x)≠0 ∧
    actualOldOrdinaryVariableSpinHden432 steps (actualHistoryRealEmbed432 x)≠0:=by
  let p:=actualHistoryRealEmbed432 x
  let k:=2/(3*Real.pi)^2
  have hk:0<k:=by dsimp [k]; positivity
  have hp0:p≠0:=by
    intro he; apply h0; funext i
    have h:=congrFun he i
    change (x i:ℂ)=0 at h
    exact_mod_cast h
  have hn:0<‖p‖:=norm_pos_iff.mpr hp0
  have hDn:k*‖p‖^2≤(actualOldOrdinarySpinPrincipalDLiteral432 steps p).re:=
    (mul_le_mul_of_nonneg_left (actualOldOrdinaryRealEmbedNormSqLe432 x) hk.le).trans
      (actualOldOrdinaryVariableDRealCone432 steps x hx)
  have hHn:k*‖p‖^2≤‖actualOldOrdinaryVariableSpinHden432 steps p‖:=
    actualOldOrdinaryVariableBandRealCone432 steps hodd x hx
  have hkn:0<k*‖p‖^2:=by positivity
  constructor
  · intro he
    change actualOldOrdinarySpinPrincipalDLiteral432 steps p=0 at he
    rw [he,Complex.zero_re] at hDn
    linarith
  · intro he
    change actualOldOrdinaryVariableSpinHden432 steps p=0 at he
    rw [he,norm_zero] at hHn
    linarith

theorem actualOldOrdinaryRealAliasNonzero432(L:ℕ)(hL:0<L)(x:Fin 4→ℝ)
    (hx:∀i,|x i|≤Real.pi)(h0:x≠0)(l:HistAlias L):
    histAliasMomentum L (actualHistoryRealEmbed432 x) l≠0:=by
  intro he
  apply h0
  funext i
  have hc:=actualOldAliasScaledMomentumExact432 L hL (actualHistoryRealEmbed432 x) l i
  rw [he] at hc
  have hr:=congrArg Complex.re hc
  simp [actualHistoryRealEmbed432,Complex.add_re,Complex.mul_re] at hr
  have hA:((actualHistAliasOffset432 L l i:ℤ):ℝ)=0:=by
    by_contra hn
    have hnZ:actualHistAliasOffset432 L l i≠0:=by exact_mod_cast hn
    have hh:1≤|(actualHistAliasOffset432 L l i:ℝ)|:=by
      have hi:(1:ℤ)≤|actualHistAliasOffset432 L l i|:=by
        by_cases h:0≤actualHistAliasOffset432 L l i
        · rw [abs_of_nonneg h];omega
        · rw [abs_of_neg (lt_of_not_ge h)];omega
      exact_mod_cast hi
    have hrr:|x i|=2*Real.pi*|(actualHistAliasOffset432 L l i:ℝ)|:=by
      rw [show x i=-(2*Real.pi*(actualHistAliasOffset432 L l i:ℝ)) by linarith,
        abs_neg,abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
    nlinarith [hx i,mul_le_mul_of_nonneg_left hh (by positivity:0≤2*Real.pi),Real.pi_pos]
  rw [hA,mul_zero,add_zero] at hr
  exact hr.symm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryRealPuncturedDen432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryRealAliasNonzero432
