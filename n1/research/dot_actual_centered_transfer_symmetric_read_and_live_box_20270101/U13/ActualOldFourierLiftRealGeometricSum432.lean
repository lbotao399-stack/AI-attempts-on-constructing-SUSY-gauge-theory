import ActualOldFourierLiftGeometricSum432

/-! Exact real scalar geometric sum corresponding to the
actual four-dimensional Fourier lift weights. This turns
the proved finite ENNReal lift sum into genuine Summable
real functions, not a default tsum of a divergent series.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section

theorem actualOldLiftRealGeometricSummable432(q:ℝ)(hq:0≤q)(h1:q<1):
    Summable(fun z:LiftVector=>q^actualOldLiftNormOne432 z):=by
  have hq':ENNReal.ofReal q<1:=by simpa using (ENNReal.ofReal_lt_ofReal_iff (show 0<(1:ℝ) by norm_num)).2 h1
  have h:=ENNReal.summable_toReal (actualOldLiftAbsGeometricFinite432 (ENNReal.ofReal q) hq')
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_ofReal hq] using h

theorem actualOldLiftRealGeometricSum432(q:ℝ)(hq:0≤q)(h1:q<1):
    (∑'z:LiftVector,q^actualOldLiftNormOne432 z)=((1+q)/(1-q))^4:=by
  have hq':ENNReal.ofReal q<1:=by simpa using (ENNReal.ofReal_lt_ofReal_iff (show 0<(1:ℝ) by norm_num)).2 h1
  have hs:=actualOldLiftRealGeometricSummable432 q hq h1
  have he:ENNReal.ofReal (∑'z:LiftVector,q^actualOldLiftNormOne432 z)=
      (actualOldIntGeo432 (ENNReal.ofReal q))^4:=by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun z=>pow_nonneg hq _) hs]
    simp_rw [ENNReal.ofReal_pow hq,actualOldLiftAbsGeometricSum432]
  have hr:=congrArg ENNReal.toReal he
  have hsum:0≤∑'z:LiftVector,q^actualOldLiftNormOne432 z:=tsum_nonneg(fun z=>pow_nonneg hq _)
  have hsub:1-ENNReal.ofReal q≠0:=ne_of_gt (tsub_pos_of_lt hq')
  have hinv:(1-ENNReal.ofReal q)⁻¹≠∞:=ENNReal.inv_ne_top.mpr hsub
  have hmul:ENNReal.ofReal q*(1-ENNReal.ofReal q)⁻¹≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hinv
  rw [ENNReal.toReal_ofReal hsum,ENNReal.toReal_pow,actualOldIntGeo432,
    ENNReal.toReal_add hinv hmul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hq'.le ENNReal.one_ne_top,
    ENNReal.toReal_ofReal hq,ENNReal.toReal_one] at hr
  rw [hr]
  congr 1
  rw [div_eq_mul_inv]
  ring

theorem actualOldLiftExpGeometricSummable432(δ:ℝ)(hδ:0<δ):
    Summable(fun z:LiftVector=>Real.exp(-δ*(actualOldLiftNormOne432 z:ℝ))):=by
  have h:=actualOldLiftRealGeometricSummable432 (Real.exp(-δ)) (Real.exp_nonneg _) (by
    rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδ))
  simpa only [←Real.exp_nat_mul,←neg_mul,mul_comm] using h

theorem actualOldLiftExpGeometricSum432(δ:ℝ)(hδ:0<δ):
    (∑'z:LiftVector,Real.exp(-δ*(actualOldLiftNormOne432 z:ℝ)))=
      ((1+Real.exp(-δ))/(1-Real.exp(-δ)))^4:=by
  have h:=actualOldLiftRealGeometricSum432 (Real.exp(-δ)) (Real.exp_nonneg _) (by
    rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδ))
  simpa only [←Real.exp_nat_mul,←neg_mul,mul_comm] using h

end
end Step17Source.Occupied.Marked
