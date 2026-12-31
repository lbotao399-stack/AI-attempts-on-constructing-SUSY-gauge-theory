import ActualHistoryAliasQNorm432

/-! Fixed numerical sine bound on the actual enlarged
fundamental real intervals. No variable-depth constants. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualHistSinLinearLower432 (t:ℝ)(ht:0≤t)(hmax:t≤3*Real.pi/4):
    (2/(3*Real.pi))*t≤Real.sin t:=by
  have hp:0<Real.pi:=Real.pi_pos
  by_cases h:t≤Real.pi/2
  · apply (le_trans _ (Real.mul_le_sin ht h))
    apply mul_le_mul_of_nonneg_right _ ht
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith
  · have h1:0≤Real.pi-t:=by linarith
    have h2:Real.pi-t≤Real.pi/2:=by linarith
    have hs:=Real.mul_le_sin h1 h2
    rw [Real.sin_pi_sub] at hs
    apply (le_trans _ hs)
    have hp0:Real.pi≠0:=hp.ne'
    field_simp [hp0] <;> nlinarith

theorem actualHistAbsSinLinearLower432 (x:ℝ)(hx:|x|≤3*Real.pi/2):
    |x|/(3*Real.pi)≤|Real.sin (x/2)|:=by
  have ht:0≤|x|/2:=by positivity
  have hmax:|x|/2≤3*Real.pi/4:=by linarith
  have hs:=actualHistSinLinearLower432 (|x|/2) ht hmax
  have hlin:|x|/(3*Real.pi)=(2/(3*Real.pi))*(|x|/2):=by ring
  rw [hlin]
  by_cases h:0≤x
  · rw [abs_of_nonneg h] at hs
    simpa only [abs_of_nonneg h] using hs.trans (le_abs_self (Real.sin (x/2)))
  · rw [abs_of_nonpos (le_of_not_ge h),neg_div,Real.sin_neg] at hs
    simpa only [abs_of_nonpos (le_of_not_ge h),neg_div] using hs.trans (neg_le_abs (Real.sin (x/2)))

theorem actualHistQScaleLower432 (p:HistMomentum)(i:Fin 4)
    (hx:|(p i).re|≤3*Real.pi/2)(η:ℝ)(hy:|(p i).im|≤η):
    (2*Real.exp (-η/2)/(3*Real.pi))*|(p i).re|≤‖histQ p i‖:=by
  have hsin:=actualHistAbsSinLinearLower432 (p i).re hx
  have he:Real.exp (-η/2)≤Real.exp (-(p i).im/2):=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).2])
  calc
    _=2*Real.exp (-η/2)*(|(p i).re|/(3*Real.pi)):=by ring
    _≤2*Real.exp (-(p i).im/2)*|Real.sin ((p i).re/2)|:=by
      apply mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hsin
        (by positivity) (by positivity)
    _≤_:=actualHistQRealSineLower432 p i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistQScaleLower432
