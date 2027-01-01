import ActualHistoryAliasLineDecay432
import ActualHistoryCumulativeExtraBoxPrice432

/-! Actual centered box is the normalized line with its true
phase. Common box powers provide the four-axis alias weight;
extra physical prefix boxes have one uniform exponential fee. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistBoxCoordLine432 (L:ℕ)(p:HistMomentum)(i:Fin 4):
    actualHistBoxCoord432 L (p i)=
      Complex.exp (-Complex.I*(((L-1)/2:ℕ):ℂ)*p i)*histLine L p i/(L:ℂ):=by
  unfold actualHistBoxCoord432 histLine
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.exp_add]
  congr 1
  ring

theorem actualHistCenteredPhaseAliasCap432 (P:ℕ)(hP:0<P)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)(η:ℝ)(hη:0≤η)(hp:|(p i).im|≤η):
    ‖Complex.exp (-Complex.I*(((P-1)/2:ℕ):ℂ)*histAliasMomentum P p l i)‖≤Real.exp η:=by
  have hPr:0<(P:ℝ):=by exact_mod_cast hP
  have hc:((((P-1)/2:ℕ):ℝ))≤P:=by exact_mod_cast (show (P-1)/2≤P by omega)
  have hNorm:=actualHistExpLinearCap432 (-((((P-1)/2:ℕ):ℝ))) P
    (histAliasMomentum P p l i) (by simpa using hc)
  have hi:|(histAliasMomentum P p l i).im|≤η/(P:ℝ):=by
    rw [actualHistAliasImag432 P hP p l i,abs_div,abs_of_pos hPr]
    exact div_le_div_of_nonneg_right hp hPr.le
  calc
    _≤Real.exp ((P:ℝ)*|(histAliasMomentum P p l i).im|):=by
      simpa only [Complex.ofReal_neg,Complex.ofReal_natCast,mul_neg,neg_mul] using hNorm
    _≤_:=Real.exp_le_exp.mpr (by
      simpa [mul_comm] using (le_div_iff₀ hPr).mp hi)

theorem actualHistBoxCoordAliasDecay432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)(η:ℝ)(hη:0≤η)
    (hx:|(p i).re|≤3*Real.pi/2)(hy:|(p i).im|≤η):
    ‖actualHistBoxCoord432 P (histAliasMomentum P p l i)‖≤
      (Real.exp η*actualHistAliasLineConstant432 η)/(1+|actualHistAliasRealOffset432 P l i|):=by
  rw [actualHistBoxCoordLine432,norm_div,norm_mul,Complex.norm_natCast]
  have hP0:0<P:=by omega
  simp only [mul_div_assoc]
  exact mul_le_mul (actualHistCenteredPhaseAliasCap432 P hP0 p l i η hη hy)
    (actualHistAliasLineDecay432 P hP p l i η hη hx hy)
    (by positivity) (Real.exp_pos η).le

def actualHistAliasWeight432 (P J:ℕ)(l:HistAlias P):ℝ:=
  ∏i:Fin 4,(1+|actualHistAliasRealOffset432 P l i|)⁻¹^J

theorem actualHistCommonBoxAliasDecay432 (P J:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(η:ℝ)(hη:0≤η)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤η):
    ‖histBox P (histAliasMomentum P p l)^J‖≤
      (Real.exp η*actualHistAliasLineConstant432 η)^(4*J)*actualHistAliasWeight432 P J l:=by
  rw [norm_pow]
  change ‖∏i:Fin 4,actualHistBoxCoord432 P (histAliasMomentum P p l i)‖^J≤_
  rw [norm_prod,←Finset.prod_pow]
  simp only [actualHistAliasWeight432]
  have hprod: (Real.exp η*actualHistAliasLineConstant432 η)^(4*J)=
    ∏i:Fin 4,(Real.exp η*actualHistAliasLineConstant432 η)^J:=by
    simp [Finset.prod_const,pow_mul,Nat.mul_comm]
  rw [hprod,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    rw [←mul_pow,←div_eq_mul_inv]
    exact pow_le_pow_left₀ (norm_nonneg _) (actualHistBoxCoordAliasDecay432 P hP p l i η hη (hx i) (hy i)) J

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCommonBoxAliasDecay432
