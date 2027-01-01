import ActualOldNativeTOneStepRemainderBound432
import ActualOldNativePrincipalF2InvBound432

/-! Exact original nonprincipal A0 scalar pricing, pays true alias
radius d via Gmer denominator d² and fine Q numerator d. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldNativeA0NonprincipalPrice432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(i j:Fin 4)
    (G F g Sp V B Q D E:ℝ)
    (hG:0≤G)(hF:0≤F)(hg:0<g)(hSp:0≤Sp)(hV:0<V)(hB:0≤B)(hQ:0≤Q)(hD:0<D)(hE:0≤E)
    (hGi:‖(actualOldDiagonalHistory432 steps).Gmer (histAliasMomentum step.L p l) i‖≤
      G*(step.L:ℝ)^2/(actualOldNativeAliasRadius432 step.L l)^2)
    (hGm:‖histMeanGmer (actualOldDiagonalHistory432 steps) (histAliasMomentum step.L p l)‖≤
      G*(step.L:ℝ)^2/(actualOldNativeAliasRadius432 step.L l)^2)
    (hFi:‖histFilterStar step.L step.J (histAliasMomentum step.L p l) i‖≤F*(step.L:ℝ)*actualHistAliasWeight432 step.L step.J l)
    (hgi:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p i‖)
    (hgj:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p j‖)
    (hS:‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).s p‖≤Sp)
    (hv:V≤‖histVregular (actualOldDiagonalHistory432 steps) step p‖)
    (hb:‖histLocalBoxPower step (-(histAliasMomentum step.L p l))‖≤B*actualHistAliasWeight432 step.L step.J l)
    (hline:‖histLine step.L (histAliasMomentum step.L p l) i‖≤(step.L:ℝ)*E)
    (hline':‖histLine step.L (-(histAliasMomentum step.L p l)) i‖≤(step.L:ℝ)*E)
    (hq:‖histQ (histAliasMomentum step.L p l) i‖≤Q*actualOldNativeAliasRadius432 step.L l/(step.L:ℝ))
    (hqs:‖histQstar p j‖≤Q)
    (hd:D≤‖actualRegularHscalar (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) p‖):
    ‖actualA0NonprincipalSymbol (actualOldDiagonalHistory432 steps) step p l i j‖≤
       (G*F*Sp/g+Q*B*(G/V+G*E^2/g)*Q/(g*D))/(step.L:ℝ)*
        actualHistAliasWeight432 step.L step.J l:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let L:ℝ:=step.L
  let k:=histAliasMomentum step.L p l
  let d:=actualOldNativeAliasRadius432 step.L l
  let W:=actualHistAliasWeight432 step.L step.J l
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hd1:1≤d:=actualOldNativeAliasRadiusOne432 _ _
  have hd0:0<d:=by linarith
  have hW:0≤W:=actualHistAliasWeightNonnegative432 _ _ _
  have hFirst:‖if i=j then S.Gmer k i*histFilterStar step.L step.J k i*O.s p/
      ((step.L:ℂ)^4*O.Ghat p i) else 0‖≤(G*F*Sp/g)/L*W:=by
    split
    · rw [norm_div,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _≤ (G*L^2/d^2)*(F*L*W)*Sp/(L^4*‖O.Ghat p i‖):=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hGi hFi (norm_nonneg _) (by positivity))
            hS (norm_nonneg _) (by positivity)) (by positivity)
        _≤ (G*L^2/d^2)*(F*L*W)*Sp/(L^4*g):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul_of_nonneg_left hgi (by positivity))
        _=(G*F*Sp/g)/L*W/d^2:=by field_simp [hL.ne',hg.ne',hd0.ne'] <;> ring
        _≤_:=div_le_self (by positivity) (by nlinarith)
    · rw [norm_zero];positivity
  have hMean:‖histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)‖≤(G/V)/d^2:=by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _≤ (G*L^2/d^2)/(L^2*‖histVregular S step p‖):=div_le_div_of_nonneg_right hGm (by positivity)
      _≤ (G*L^2/d^2)/(L^2*V):=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hv (by positivity))
      _=_:=by field_simp [hL.ne',hV.ne',hd0.ne'] <;> ring
  have hLine:‖S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/
          ((step.L:ℂ)^4*O.Ghat p i)‖≤(G*E^2/g)/d^2:=by
    rw [norm_div,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _≤ (G*L^2/d^2)*(L*E)*(L*E)/(L^4*‖O.Ghat p i‖):=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hGi hline (norm_nonneg _) (by positivity)) hline'
          (norm_nonneg _) (by positivity)) (by positivity)
      _≤ (G*L^2/d^2)*(L*E)*(L*E)/(L^4*g):=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hgi (by positivity))
      _=_:=by field_simp [hL.ne',hg.ne',hd0.ne'] <;> ring
  have hBracket:‖histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/((step.L:ℂ)^4*O.Ghat p i)‖≤
      (G/V+G*E^2/g)/d^2:=(norm_sub_le _ _).trans ((add_le_add hMean hLine).trans_eq (by ring))
  have hSecond:‖histQ k i*histLocalBoxPower step (-k)*
      (histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/((step.L:ℂ)^4*O.Ghat p i))*
      histQstar p j/(O.Ghat p j*actualRegularHscalar O p)‖≤
      Q*B*(G/V+G*E^2/g)*Q/(g*D)/L*W:=by
    rw [norm_div,norm_mul,norm_mul,norm_mul,norm_mul]
    calc
      _≤ (Q*d/L)*(B*W)*((G/V+G*E^2/g)/d^2)*Q/(‖O.Ghat p j‖*‖actualRegularHscalar O p‖):=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul hq hb (norm_nonneg _) (by positivity))
          hBracket (norm_nonneg _) (by positivity)) hqs (norm_nonneg _) (by positivity)) (by positivity)
      _≤ (Q*d/L)*(B*W)*((G/V+G*E^2/g)/d^2)*Q/(g*D):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul hgj hd hD.le (norm_nonneg _))
      _=Q*B*(G/V+G*E^2/g)*Q/(g*D)/L*W/d:=by field_simp [hL.ne',hg.ne',hD.ne',hV.ne',hd0.ne'] <;> ring
      _≤_:=div_le_self (by positivity) hd1
  exact (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0NonprincipalPrice432
