import ActualOldBareRealHistoryCore432
import ActualHistoryUniformPoleAnalytic432

/-! Literal original bare Δ nonprincipal denominator on actual
odd ordinary cumulative aliases. No hard2 rescaling or hard rem. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldBareAliasSlotSine432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)
    (hx:|(p i).re|≤3*Real.pi/2):
    ((actualHistAliasRealOffset432 P l i)^2+
      (if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/(36*(P:ℝ)^2)≤
      4*Real.sin ((histAliasMomentum P p l i).re/2)^2:=by
  let d:=actualHistAliasRealOffset432 P l i
  let x:ℝ:=(histAliasMomentum P p l i).re
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  by_cases hd:d=0
  · change (d^2+(if d=0 then 0 else 1:ℝ))/(36*(P:ℝ)^2)≤4*Real.sin (x/2)^2
    simp [hd]
    positivity
  · have hxU:|x|≤3*Real.pi/2:=actualHistAliasRealUpper432 P hP p l i hx
    have hxL:(Real.pi/4)*(1+|d|)/(P:ℝ)≤|x|:=
      actualHistAliasRealLower432 P hP p l i hx hd
    have hsin:(1+|d|)/(12*(P:ℝ))≤|Real.sin (x/2)|:=by
      calc
        _=((Real.pi/4)*(1+|d|)/(P:ℝ))/(3*Real.pi):=by field_simp [Real.pi_ne_zero,hPr.ne']; ring
        _≤|x|/(3*Real.pi):=div_le_div_of_nonneg_right hxL (by positivity)
        _≤_:=actualHistAbsSinLinearLower432 x hxU
    have hsq:=pow_le_pow_left₀ (by positivity : 0≤(1+|d|)/(12*(P:ℝ))) hsin 2
    rw [sq_abs] at hsq
    change (d^2+(if d=0 then 0 else 1:ℝ))/(36*(P:ℝ)^2)≤4*Real.sin (x/2)^2
    rw [if_neg hd]
    calc
      _≤(1+|d|)^2/(36*(P:ℝ)^2):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [sq_abs d,abs_nonneg d]
      _=4*((1+|d|)/(12*(P:ℝ)))^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hsq (by norm_num)

theorem actualOldBareNonprincipalSineSum432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2):
    (1+actualHistAliasSquare432 P l)/(36*(P:ℝ)^2)≤
      ∑i:Fin 4,4*Real.sin ((histAliasMomentum P p l i).re/2)^2:=by
  classical
  obtain ⟨j,hj⟩:=actualHistNonprincipalOffsetExists432 P (by omega) l hl
  have hCount:(1:ℝ)≤∑i:Fin 4,(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ):=by
    calc
      _=(if actualHistAliasRealOffset432 P l j=0 then 0 else 1:ℝ):=by simp [hj]
      _≤_:=Finset.single_le_sum (f:=fun i:Fin 4=>(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))
        (fun i _=>by split <;> norm_num) (Finset.mem_univ j)
  calc
    _≤(actualHistAliasSquare432 P l+
        ∑i:Fin 4,(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/(36*(P:ℝ)^2):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _=∑i:Fin 4,((actualHistAliasRealOffset432 P l i)^2+
        (if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/(36*(P:ℝ)^2):=by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      rfl
    _≤_:=Finset.sum_le_sum (fun i _=>actualOldBareAliasSlotSine432 P hP p l i (hx i))

theorem actualOldBareNonprincipalDenominator432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)≤
      ‖actualOldBarePoleSplit432.s (histAliasMomentum P p l)‖:=by
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  let k:=histAliasMomentum P p l
  have hq:∀i,|(k i).im|≤(1/100:ℝ)/(P:ℝ):=by
    intro i
    dsimp [k]
    rw [actualHistAliasImag432 P (by omega),abs_div,abs_of_pos hPr]
    exact div_le_div_of_nonneg_right (hy i) hPr.le
  have hSmall:∀i,|(k i).im|≤1:=by
    intro i
    apply (hq i).trans
    apply (div_le_iff₀ hPr).mpr
    linarith
  have hErr:(∑i:Fin 4,2*(k i).im^2)≤(1/1250:ℝ)/(P:ℝ)^2:=by
    calc
      _≤∑i:Fin 4,2*((1/100:ℝ)/(P:ℝ))^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hq i) 2) (by norm_num)
      _=_:=by simp [nsmul_eq_mul]; ring
  have hΔ:=actualHistDeltaRealLower432 k hSmall
  rw [Finset.sum_sub_distrib] at hΔ
  have hSin:=actualOldBareNonprincipalSineSum432 P hP p l hl hx
  have hD:0≤actualHistAliasSquare432 P l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hLin: (1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)≤(histDelta k).re:=by
    have hAbsorb:(1/1250:ℝ)/(P:ℝ)^2≤
        (1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg hD (sq_nonneg (P:ℝ))]
    have hHalf:(1+actualHistAliasSquare432 P l)/(36*(P:ℝ)^2)=
        2*((1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)):=by ring
    linarith
  exact hLin.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem actualOldBareGmerAliasBound432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100)(i:Fin 4):
    ‖actualOldBarePoleSplit432.Gmer (histAliasMomentum P p l) i‖≤
      72*(P:ℝ)^2/(1+actualHistAliasSquare432 P l):=by
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  have hD:0≤actualHistAliasSquare432 P l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hDen:=actualOldBareNonprincipalDenominator432 P hP p l hl hx hy
  rw [actualOldBareSourceEqual432,actualOrdinaryBareGmer432,norm_div,norm_one]
  change (1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)≤‖histDelta (histAliasMomentum P p l)‖ at hDen
  calc
    _≤1/((1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)):=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hDen
    _=_:=by field_simp [show (1+actualHistAliasSquare432 P l)≠0 by positivity,hPr.ne']

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBareNonprincipalDenominator432
#print axioms Step17Source.Occupied.HardTwo.actualOldBareGmerAliasBound432
