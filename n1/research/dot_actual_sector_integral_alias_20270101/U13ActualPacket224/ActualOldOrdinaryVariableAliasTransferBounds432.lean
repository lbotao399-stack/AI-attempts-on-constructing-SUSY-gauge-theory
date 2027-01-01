import ActualHistoryAliasBoxDecay432
import ActualOldNativePrincipalF2InvBound432
/-! Same original variable-m alias transfer coefficient h_L(q)^m/√L.
Exact actual common-box upper and principal complex lower donors,
including inverse squared principal transfer bound O(L). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryVariableAliasT432(L m:ℕ)(p:HistMomentum)(l:HistAlias L):ℂ:=
  ((Real.sqrt (L:ℝ):ℝ):ℂ)⁻¹*histBox L (histAliasMomentum L p l)^m

theorem actualOldOrdinaryVariableAliasTUpper432(L m:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(l:HistAlias L)(η:ℝ)(hη:0≤η)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤η):
    ‖actualOldOrdinaryVariableAliasT432 L m p l‖≤
      (Real.exp η*actualHistAliasLineConstant432 η)^(4*m)*actualHistAliasWeight432 L m l/
        Real.sqrt (L:ℝ):=by
  unfold actualOldOrdinaryVariableAliasT432
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (actualHistCommonBoxAliasDecay432 L m hodd p l η hη hx hy) (by positivity)

theorem actualOldOrdinaryVariableAliasTPrincipalLower432(L m:ℕ)(hL:0<L)
    (p:HistMomentum)(w:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w):
    (actualOldNativePrincipalBoxLower432 w)^m/Real.sqrt (L:ℝ)≤
      ‖actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL)‖:=by
  unfold actualOldOrdinaryVariableAliasT432
  rw [histAliasPrincipalMomentum L hL p,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),norm_pow,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (actualOldNativePrincipalBoxLowerPositive432 w).le
      (actualOldNativePrincipalBoxComplexLower432 L hL p w hw hw1 hw0 hx hy) m) (by positivity)

theorem actualOldOrdinaryVariableAliasTPrincipalSquareInv432(L m:ℕ)(hL:0<L)
    (p:HistMomentum)(w:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w):
    actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL)≠0 ∧
    ‖(actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL)^2)⁻¹‖≤
      (L:ℝ)/(actualOldNativePrincipalBoxLower432 w)^(2*m):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  let c:=actualOldNativePrincipalBoxLower432 w
  have hc:0<c:=actualOldNativePrincipalBoxLowerPositive432 w
  have h:=actualOldOrdinaryVariableAliasTPrincipalLower432 L m hL p w hw hw1 hw0 hx hy
  have ht:0<‖actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL)‖:=
    lt_of_lt_of_le (by positivity) h
  refine ⟨norm_pos_iff.mp ht,?_⟩
  rw [norm_inv,norm_pow]
  have hs: (c^m/Real.sqrt (L:ℝ))^2≤‖actualOldOrdinaryVariableAliasT432 L m p (histPrincipalAlias L hL)‖^2:=
    pow_le_pow_left₀ (by positivity) h 2
  calc
    _≤((c^m/Real.sqrt (L:ℝ))^2)⁻¹:=inv_anti₀ (by positivity) hs
    _=_:=by
      rw [div_pow,Real.sq_sqrt hLr.le,inv_div,←pow_mul]
      simp [c,Nat.mul_comm]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAliasTUpper432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAliasTPrincipalLower432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAliasTPrincipalSquareInv432
