import ActualOldOrdinaryWilsonComplexConeKernel432
/-! Same actual centered odd alias geometry, nonprincipal axis μ.
On a fixed small coarse strip η the real alias lower overwhelms
imaginary L^-1 tilt, so (1/L)|sin q/(Ω+K)|≤C/(1+|center lμ|).
No principal momentum assertion. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryWilsonNonprincipalAliasKernel432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(l:HistAlias L)(μ i:Fin 4)(η:ℝ)(hη:0≤η)
    (hη1:4*η≤1)(hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η)
    (hμ:actualHistAliasRealOffset432 L l μ≠0):
    ‖actualOldOrdinaryBandKernelLiteral432 i (histAliasMomentum L p l)‖/(L:ℝ)≤
      (32/(actualOldOrdinaryWilsonConeC432*Real.pi))/
        (1+|actualHistAliasRealOffset432 L l μ|):=by
  let q:=histAliasMomentum L p l
  let x:=fun j=> (q j).re
  let y:=fun j=> (q j).im
  let X:=actualOldOrdinaryWilsonL1Real432 x
  let Y:=actualOldOrdinaryWilsonL1Real432 y
  let c:=actualOldOrdinaryWilsonConeC432
  let k:=actualOldOrdinaryWilsonConeκ432
  let d:=1+|actualHistAliasRealOffset432 L l μ|
  have hd:0<d:=by dsimp [d];positivity
  have hd1:1≤d:=by dsimp [d];linarith [abs_nonneg (actualHistAliasRealOffset432 L l μ)]
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hc:0<c:=by dsimp [c,actualOldOrdinaryWilsonConeC432];positivity
  have hk:0<k:=by dsimp [k,actualOldOrdinaryWilsonConeκ432];positivity
  have hxq:∀j,|x j|≤3*Real.pi/2:=fun j=>actualHistAliasRealUpper432 L hodd p l j (hx j)
  have hyq:∀j,|y j|≤η/(L:ℝ):=by
    intro j
    dsimp [y,q]
    rw [actualHistAliasImag432 L hL p l j,abs_div,abs_of_pos hLr]
    exact div_le_div_of_nonneg_right (hy j) hLr.le
  have hY:Y≤4*η/(L:ℝ):=by
    dsimp [Y,actualOldOrdinaryWilsonL1Real432]
    calc
      _≤∑j:Fin 4,η/(L:ℝ):=Finset.sum_le_sum (fun j _=>hyq j)
      _=_:=by simp [nsmul_eq_mul,mul_div_assoc]
  have hY1:Y≤1:=hY.trans ((div_le_iff₀ hLr).mpr (by linarith))
  have hX:(Real.pi/4)*d/(L:ℝ)≤X:=
    (actualHistAliasRealLower432 L hodd p l μ (hx μ) hμ).trans
      (actualOldOrdinaryWilsonL1Coord432 x μ)
  have hXp:0<X:=lt_of_lt_of_le (by positivity) hX
  have hcone:Y≤k*X:=by
    calc
      _≤4*η/(L:ℝ):=hY
      _≤k*((Real.pi/4)*d/(L:ℝ)):=by
        apply (div_le_iff₀ hLr).mpr
        have hh:4*η≤k*Real.pi/4:=by dsimp [k] at *;linarith
        rw [show k*((Real.pi/4)*d/(L:ℝ))*(L:ℝ)=k*(Real.pi/4)*d by field_simp [hLr.ne']]
        nlinarith [mul_nonneg (by positivity:0≤k*(Real.pi/4)) (sub_nonneg.mpr hd1)]
      _≤_:=mul_le_mul_of_nonneg_left hX hk.le
  have h:=actualOldOrdinaryWilsonComplexConeKernel432 x y hxq hXp hY1 hcone i
  have hq:∀j,(x j:ℂ)+(y j:ℂ)*Complex.I=q j:=by intro j;exact Complex.re_add_im (q j)
  rw [show (fun j => (x j:ℂ)+(y j:ℂ)*Complex.I)=q by funext j;exact hq j] at h
  change ‖actualOldOrdinaryBandKernelLiteral432 i q‖/(L:ℝ)≤_
  calc
    _≤(8/(c*X))/(L:ℝ):=div_le_div_of_nonneg_right h hLr.le
    _≤(8/(c*((Real.pi/4)*d/(L:ℝ))))/(L:ℝ):=by
      apply div_le_div_of_nonneg_right _ hLr.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hX hc.le)
    _=_:=by
      change (8/(c*((Real.pi/4)*d/(L:ℝ))))/(L:ℝ)=(32/(c*Real.pi))/d
      field_simp [hLr.ne',hc.ne',hd.ne',Real.pi_ne_zero] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonNonprincipalAliasKernel432
