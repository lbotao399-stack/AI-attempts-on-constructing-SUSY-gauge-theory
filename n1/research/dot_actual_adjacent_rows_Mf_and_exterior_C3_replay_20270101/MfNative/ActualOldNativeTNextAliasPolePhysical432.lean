import ActualOldNativeTNonprincipalPoleScaled432
import ActualOldBareRealHistoryCore432
import ActualHistoryNormalizedAliasDenominator432

/-! True old bare-history normalized next-step alias pole, and
literal q(k) linear bound, no arbitrary denominator hypothesis. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

def actualOldNativeAliasRadius432(L:ℕ)(l:HistAlias L):ℝ:=
  Real.sqrt (1+actualHistAliasSquare432 L l)

theorem actualOldNativeAliasRadiusOne432(L:ℕ)(l:HistAlias L):
    1≤actualOldNativeAliasRadius432 L l:=by
  unfold actualOldNativeAliasRadius432
  have h:0≤actualHistAliasSquare432 L l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
  linarith

theorem actualOldNativeAliasOffsetRadius432(L:ℕ)(l:HistAlias L)(i:Fin 4):
    |actualHistAliasRealOffset432 L l i|≤actualOldNativeAliasRadius432 L l:=by
  unfold actualOldNativeAliasRadius432
  apply (Real.le_sqrt (abs_nonneg _) (by
    have h:0≤actualHistAliasSquare432 L l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    linarith)).mpr
  rw [sq_abs]
  have h:(actualHistAliasRealOffset432 L l i)^2≤actualHistAliasSquare432 L l:=
    Finset.single_le_sum (fun j _=>sq_nonneg (actualHistAliasRealOffset432 L l j)) (Finset.mem_univ i)
  linarith

theorem actualOldNativeNextAliasPoleLower432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hL:step.L%2=1)
    (p:HistMomentum)(l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1/288:ℝ)*(actualOldNativeAliasRadius432 step.L l)^2/(step.L:ℝ)^2≤
      ‖(actualOldDiagonalHistory432 steps).s (histAliasMomentum step.L p l)‖:=by
  have hs:0≤1+actualHistAliasSquare432 step.L l:=by
    have h:0≤actualHistAliasSquare432 step.L l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    linarith
  unfold actualOldNativeAliasRadius432
  rw [Real.sq_sqrt hs,actualOldHistorySourceEqual432]
  exact (actualOrdinaryBareHistoryOneStepAliasDenominator432 steps step.L hL p l hl hx hy).trans'
    (by ring_nf; exact le_rfl)

theorem actualOldNativeAliasQLinear432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4)
    (hP:‖p i‖≤6)(hy:|(p i).im|≤1/100):
    ‖histQ (histAliasMomentum step.L p l) i‖≤
      ((2+Real.exp 1)*(6+2*Real.pi))*actualOldNativeAliasRadius432 step.L l/(step.L:ℝ):=by
  let k:=histAliasMomentum step.L p l
  let L:ℝ:=step.L
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hL1:1≤L:=by dsimp [L];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr step.hL.ne')
  let d:=actualOldNativeAliasRadius432 step.L l
  have hd:1≤d:=actualOldNativeAliasRadiusOne432 step.L l
  have hoff:|actualHistAliasRealOffset432 step.L l i|≤d:=actualOldNativeAliasOffsetRadius432 step.L l i
  have he:k i=(p i+(2*Real.pi:ℂ)*(actualHistAliasRealOffset432 step.L l i:ℂ))/(step.L:ℂ):=by
    have hoffset : (actualHistAliasRealOffset432 step.L l i:ℂ)=
        ((l i).val:ℂ)-(((step.L-1)/2:ℕ):ℂ):=by
      unfold actualHistAliasRealOffset432 actualHistAliasOffset432
      push_cast
      rfl
    rw [hoffset]
    rfl
  have hk:‖k i‖≤(6+2*Real.pi)*d/L:=by
    rw [he,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hL.le
    calc
      _≤‖p i‖+‖(2*Real.pi:ℂ)*(actualHistAliasRealOffset432 step.L l i:ℂ)‖:=norm_add_le _ _
      _≤6+2*Real.pi*d:=by
        rw [norm_mul,show (2*Real.pi:ℂ)=(↑(2*Real.pi:ℝ):ℂ) by push_cast;rfl,
          Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤2*Real.pi)]
        exact add_le_add hP (mul_le_mul_of_nonneg_left hoff (by positivity))
      _≤_:=by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0≤Real.pi by positivity)]
  have him:|(k i).im|≤1:=by
    dsimp [k]
    rw [actualHistAliasImag432 step.L step.hL,abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    linarith
  have hq:‖histQ k i‖≤(2+Real.exp 1)*‖k i‖:=by
    by_cases hs:‖k i‖≤1
    · have h:=Complex.norm_exp_sub_one_le (x:=Complex.I*k i) (by simpa [norm_mul] using hs)
      unfold histQ
      calc
        _≤2*‖Complex.I*k i‖:=h
        _=2*‖k i‖:=by rw [norm_mul,Complex.norm_I,one_mul]
        _≤_:=by nlinarith [mul_nonneg (Real.exp_pos 1).le (norm_nonneg (k i))]
    · exact (actualHistQUpper432 k i 1 him).trans
        (by nlinarith [mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hs)))])
  exact (hq.trans (mul_le_mul_of_nonneg_left hk (by positivity))).trans_eq (by unfold d L;ring)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasRadiusOne432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasOffsetRadius432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNextAliasPoleLower432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasQLinear432
