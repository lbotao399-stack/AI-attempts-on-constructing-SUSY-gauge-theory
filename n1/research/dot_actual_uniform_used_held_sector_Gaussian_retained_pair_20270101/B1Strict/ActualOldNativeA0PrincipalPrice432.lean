import ActualOldNativeTOneStepRemainderBound432
import ActualOldNativePrincipalF2InvBound432

/-! Exact original principal A0 coefficient pricing. The local R_step,
not cumulative remainder, and actual Sh/L² are the scalar sources.
No principal s inverse or new fit enters. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldNativeA0PrincipalPrice432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i j:Fin 4)
    (G F g R H V B Q D:ℝ)
    (hG:0≤G)(hF:0≤F)(hg:0<g)(hR:0≤R)(hH:0≤H)(hV:0<V)(hB:0<B)(hQ:0≤Q)(hD:0<D)
    (hGi:‖(actualOldDiagonalHistory432 steps).Ghat (histScale step.L p) i‖≤G)
    (hFi:‖histFilterStar step.L step.J (histScale step.L p) i‖≤F*(step.L:ℝ))
    (hgi:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p i‖)
    (hgj:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p j‖)
    (hRi:‖histOneStepRemainder (actualOldDiagonalHistory432 steps) step p i‖≤R)
    (hSh:‖histSh (actualOldDiagonalHistory432 steps) step p‖/(step.L:ℝ)^2≤H)
    (hv:V≤‖histVregular (actualOldDiagonalHistory432 steps) step p‖)
    (hb:B≤‖histLocalBoxPower step (histScale step.L p)‖)
    (hq:‖histQ (histScale step.L p) i‖≤Q/(step.L:ℝ))
    (hqs:‖histQstar p j‖≤Q)
    (hd:D≤‖actualRegularHscalar (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) p‖):
    ‖actualA0PrincipalSymbol (actualOldDiagonalHistory432 steps) step p i j‖≤
       (G*F/g+Q*((R/g+H/V)/B)*Q/(g*D))/(step.L:ℝ):=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let L:ℝ:=step.L
  let k:=histScale step.L p
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hFirst:‖if i=j then S.Ghat k i*histFilterStar step.L step.J k i/
      ((step.L:ℂ)^2*O.Ghat p i) else 0‖≤(G*F/g)/L:=by
    split
    · rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _≤ (G*(F*L))/(L^2*‖O.Ghat p i‖):=
          div_le_div_of_nonneg_right (mul_le_mul hGi hFi (norm_nonneg _) hG) (by positivity)
        _≤ (G*(F*L))/(L^2*g):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul_of_nonneg_left hgi (by positivity))
        _=_:=by field_simp [hL.ne',hg.ne'] <;> ring
    · rw [norm_zero];positivity
  have hrem:‖histOneStepRemainder S step p i/O.Ghat p i‖≤R/g:=by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hRi (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hR hg hgi)
  have hsh:‖histSh S step p/((step.L:ℂ)^2*histVregular S step p)‖≤H/V:=by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,←div_div]
    exact (div_le_div_of_nonneg_right hSh (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hH hV hv)
  have hbkt:‖(histOneStepRemainder S step p i/O.Ghat p i-
      histSh S step p/((step.L:ℂ)^2*histVregular S step p))/histLocalBoxPower step k‖≤(R/g+H/V)/B:=by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hrem hsh)) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hB hb)
  have hSecond:‖histQ k i*((histOneStepRemainder S step p i/O.Ghat p i-
      histSh S step p/((step.L:ℂ)^2*histVregular S step p))/histLocalBoxPower step k)*
      histQstar p j/(O.Ghat p j*actualRegularHscalar O p)‖≤
      Q*((R/g+H/V)/B)*Q/(g*D)/L:=by
    rw [norm_div,norm_mul,norm_mul,norm_mul]
    calc
      _≤ (Q/L)*((R/g+H/V)/B)*Q/(‖O.Ghat p j‖*‖actualRegularHscalar O p‖):=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hq hbkt (norm_nonneg _) (by positivity))
            hqs (norm_nonneg _) (by positivity)) (by positivity)
      _≤ (Q/L)*((R/g+H/V)/B)*Q/(g*D):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul hgj hd hD.le (norm_nonneg _))
      _=_:=by ring
  exact (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0PrincipalPrice432
