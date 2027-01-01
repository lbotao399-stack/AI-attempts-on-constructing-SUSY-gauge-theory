import ActualHistoryHardTwoAliasBaseBound432
import ActualHistoryCumulativeRemainder432

/-! Actual special initial hard covariance, evaluated on
nonprincipal centered ordinary aliases. No bare Δ replacement
or fake ordinary hard-two box/κ. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistAliasSquareBound432 (P:ℕ)(hP:P%2=1)(l:HistAlias P):
    1+actualHistAliasSquare432 P l≤(P:ℝ)^2:=by
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  have hsum:actualHistAliasSquare432 P l≤(P-1:ℝ)^2:=by
    unfold actualHistAliasSquare432
    calc
      _≤∑i:Fin 4,(((P:ℝ)-1)/2)^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (actualHistAliasOffsetBound432 P hP l i) 2
      _=_:=by simp [nsmul_eq_mul]; ring
  nlinarith

theorem actualHardBaseGmerAliasBound432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100)(i:Fin 4):
    ‖actualHardTwoPoleSplit.Gmer (histAliasMomentum P p l) i‖≤
      (104*Real.exp (1/50))*(P:ℝ)^2/(1+actualHistAliasSquare432 P l):=by
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  let k:=histAliasMomentum P p l
  let D:=actualHistAliasSquare432 P l
  have hD:0≤D:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hD1:0<1+D:=by linarith
  have hDen:=actualHistHardNonprincipalDenominator432 P hP p l hl hx hy
  change (1+D)/(72*(P:ℝ)^2)≤‖actualHardTwoPoleSplit.s k‖ at hDen
  have hpos:0<‖actualHardTwoPoleSplit.s k‖:=
    (show 0<(1+D)/(72*(P:ℝ)^2) by positivity).trans_le hDen
  have hs:actualHardTwoPoleSplit.s k≠0:=norm_pos_iff.mp hpos
  have hKx:∀j,|(k j).re|≤3*Real.pi/2:=
    fun j=>actualHistAliasRealUpper432 P hP p l j (hx j)
  have hKy:∀j,|(k j).im|≤1/100:=by
    intro j
    dsimp [k]
    rw [actualHistAliasImag432 P (by omega),abs_div,abs_of_pos hPr]
    apply (div_le_iff₀ hPr).mpr
    calc
      _≤1/100:=hy j
      _≤_:=by linarith
  have hA:=actualHardTwoPrincipalAUpper432 k hKy i
  have hR:=actualHardTwoRemainderUpper432 k hKx hKy i
  have hPole:‖actualHardTwoPoleSplit.a k i/actualHardTwoPoleSplit.s k‖≤
      Real.exp (1/50)*(72*(P:ℝ)^2)/(1+D):=by
    rw [norm_div]
    calc
      _≤Real.exp (1/50)/((1+D)/(72*(P:ℝ)^2)):=
        div_le_div₀ (by positivity) hA (by positivity) hDen
      _=_:=by field_simp [hD1.ne',hPr.ne'] <;> ring
  have hRatio:1≤(P:ℝ)^2/(1+D):=(le_div_iff₀ hD1).mpr (by
    simpa [D] using actualHistAliasSquareBound432 P hP l)
  rw [actualHistGmerSplit432 actualHardTwoPoleSplit k hs i]
  calc
    _≤‖actualHardTwoPoleSplit.a k i/actualHardTwoPoleSplit.s k‖+
        ‖actualHardTwoPoleSplit.rem k i‖:=norm_add_le _ _
    _≤Real.exp (1/50)*(72*(P:ℝ)^2)/(1+D)+32*Real.exp (1/50):=
      add_le_add hPole hR
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_left hRatio (show 0≤32*Real.exp (1/50) by positivity)
      change Real.exp (1/50)*(72*(P:ℝ)^2)/(1+D)+32*Real.exp (1/50)≤_
      change _≤104*Real.exp (1/50)*(P:ℝ)^2/(1+D)
      calc
        _≤Real.exp (1/50)*(72*(P:ℝ)^2)/(1+D)+32*Real.exp (1/50)*((P:ℝ)^2/(1+D)):=add_le_add_right (by simpa only [mul_one] using h) _
        _=_:=by ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardBaseGmerAliasBound432
