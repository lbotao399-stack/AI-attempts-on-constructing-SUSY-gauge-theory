import ActualOldOrdinaryWilsonNonprincipalAliasKernel432
/-! Same actual odd nonprincipal alias: strictly positive lower
norm for Ω+K on the same strip, independently of the numerator.
No principal denominator assertion. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryWilsonNonprincipalAliasDenNonzero432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(l:HistAlias L)(μ:Fin 4)(η:ℝ)(hη:0≤η)
    (hη1:4*η≤1)(hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η)
    (hμ:actualHistAliasRealOffset432 L l μ≠0):
    actualOldOrdinaryBandOmegaLiteral432 (histAliasMomentum L p l)+
      actualOldOrdinaryBandKLiteral432 (histAliasMomentum L p l)≠0:=by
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
  have h:=actualOldOrdinaryWilsonComplexConeLower432 x y hxq hXp hY1 hcone
  have hq:(fun j => (x j:ℂ)+(y j:ℂ)*Complex.I)=q:=by
    funext j
    exact Complex.re_add_im (q j)
  dsimp only at h
  rw [hq] at h
  have hp:0<c*X^2/2:=by positivity
  change c*X^2/2≤‖actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q‖ at h
  exact norm_pos_iff.mp (hp.trans_le h)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonNonprincipalAliasDenNonzero432
