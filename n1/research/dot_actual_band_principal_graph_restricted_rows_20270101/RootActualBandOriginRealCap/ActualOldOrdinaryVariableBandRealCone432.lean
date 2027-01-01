import ActualOldOrdinaryVariableSpinReal432
import ActualOldOrdinaryWilsonRealCone432
/-! Actual original principal real D=M²(Ω+K) quadratic lower
from true scaled Wilson cone, before history width. Actual real
alias graph and Hden then give uniform quadratic norm lower,
including p=0 separately by Hden(0)=2, no pole division.
Used with actual bounded analytic Hden to choose uniform strip. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
open scoped BigOperators ComplexConjugate
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableDRealCone432(steps:List ActualOrdinaryHistoryStep)(x:Fin 4→ℝ)
    (hx:∀i,|x i|≤3*Real.pi/2):
    (2/(3*Real.pi)^2)*(∑i:Fin 4,x i^2)≤
      (actualOldOrdinarySpinPrincipalDLiteral432 steps (actualHistoryRealEmbed432 x)).re:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  let y:=fun i:Fin 4=>x i/(M:ℝ)
  have hM:=actualOldOrdinarySpinWidthPos432 steps
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hM1:1≤(M:ℝ):=by exact_mod_cast hM
  have hy:∀i,|y i|≤3*Real.pi/2:=by
    intro i
    dsimp [y]
    rw [abs_div,abs_of_nonneg hMr.le]
    exact (div_le_self (abs_nonneg _) hM1).trans (hx i)
  have hq:histScale M (actualHistoryRealEmbed432 x)=fun i=>(y i:ℂ):=by
    funext i
    simp [histScale,actualHistoryRealEmbed432,y]
  have h:=actualOldOrdinaryWilsonRealCone432 y hy
  change (2/(3*Real.pi)^2)*(∑i:Fin 4,x i^2)≤
    ((M:ℂ)^2*(actualOldOrdinaryBandOmegaLiteral432 (histScale M (actualHistoryRealEmbed432 x))+
      actualOldOrdinaryBandKLiteral432 (histScale M (actualHistoryRealEmbed432 x)))).re
  rw [hq,←Complex.ofReal_natCast,←Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  calc
    _=(M:ℝ)^2*((2/(3*Real.pi)^2)*(∑i:Fin 4,y i^2)):=by
      dsimp [y]
      simp_rw [div_pow,←Finset.sum_div]
      field_simp [hMr.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left h (by positivity)

theorem actualOldOrdinaryRealEmbedNormSqLe432(x:Fin 4→ℝ):
    ‖actualHistoryRealEmbed432 x‖^2≤∑i:Fin 4,x i^2:=by
  let S:=∑i:Fin 4,x i^2
  have hS:0≤S:=by positivity
  have h:‖actualHistoryRealEmbed432 x‖≤Real.sqrt S:=by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    change ‖(x i:ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hi:x i^2≤S:=Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
    calc
      _=Real.sqrt (x i^2):=(Real.sqrt_sq_eq_abs _).symm
      _≤_:=Real.sqrt_le_sqrt hi
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hS)

theorem actualOldOrdinaryVariableBandRealCone432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(x:Fin 4→ℝ)(hx:∀i,|x i|≤3*Real.pi/2):
    (2/(3*Real.pi)^2)*‖actualHistoryRealEmbed432 x‖^2≤
      ‖actualOldOrdinaryVariableSpinHden432 steps (actualHistoryRealEmbed432 x)‖:=by
  let p:=actualHistoryRealEmbed432 x
  let D:=actualOldOrdinarySpinPrincipalDLiteral432 steps p
  let k:=2/(3*Real.pi)^2
  have hk:0<k:=by dsimp [k];positivity
  have hD:k*‖p‖^2≤D.re:=by
    exact (mul_le_mul_of_nonneg_left (actualOldOrdinaryRealEmbedNormSqLe432 x) hk.le).trans
      (actualOldOrdinaryVariableDRealCone432 steps x hx)
  by_cases h:p=0
  · change k*‖p‖^2≤_
    rw [h,norm_zero,zero_pow (by decide),mul_zero]
    exact norm_nonneg _
  · have hn:0<‖p‖:=norm_pos_iff.mpr h
    have hDpos:0<D.re:=lt_of_lt_of_le (by positivity:0<k*‖p‖^2) hD
    have hD0:D≠0:=by intro he;rw [he,Complex.zero_re] at hDpos;linarith
    have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
    exact hD.trans (actualOldOrdinaryVariableHdenRealLower432 steps hodd p hp hD0 hDpos.le)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableDRealCone432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableBandRealCone432
