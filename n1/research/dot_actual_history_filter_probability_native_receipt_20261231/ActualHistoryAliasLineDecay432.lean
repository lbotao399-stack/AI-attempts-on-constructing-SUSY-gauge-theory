import ActualHistoryCenteredAliasGeometry432
import ActualRegularHistoryPrincipalChain432

/-! Literal alias normalized line and common box price from the
q-chain and exact centered physical digit offset. No arbitrary
filter coefficient bound or count of history depth. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistAliasLineConstant432 (η:ℝ):ℝ:=
  Real.exp η+(Real.exp η+1)/(Real.exp (-η/2)/6)

theorem actualHistQUpper432 (p:HistMomentum)(i:Fin 4)(η:ℝ)
    (hp:|(p i).im|≤η):‖histQ p i‖≤Real.exp η+1:=by
  unfold histQ
  calc
    _≤‖Complex.exp (Complex.I*p i)‖+‖(1:ℂ)‖:=norm_sub_le _ _
    _≤_:=by
      rw [norm_one,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
      exact add_le_add (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hp).1])) le_rfl

theorem actualHistAliasLineDecay432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)(η:ℝ)(hη:0≤η)
    (hx:|(p i).re|≤3*Real.pi/2)(hy:|(p i).im|≤η):
    ‖histLine P (histAliasMomentum P p l) i‖/(P:ℝ)≤
      actualHistAliasLineConstant432 η/(1+|actualHistAliasRealOffset432 P l i|):=by
  have hPn:0<P:=by omega
  have hPr:0<(P:ℝ):=by exact_mod_cast hPn
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  let k:=histAliasMomentum P p l
  let d:=actualHistAliasRealOffset432 P l i
  have hki:|(k i).im|≤η/(P:ℝ):=by
    dsimp [k]
    rw [actualHistAliasImag432 P hPn p l i,abs_div,abs_of_pos hPr]
    exact div_le_div_of_nonneg_right hy hPr.le
  have hk:|(k i).im|≤η:=hki.trans (by
    apply (div_le_iff₀ hPr).mpr
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hP1)])
  have hd:0<1+|d|:=by positivity
  have hc:0<Real.exp (-η/2)/6:=by positivity
  by_cases h0:d=0
  · have H:=actualHistLineProbabilityCap432 P k i
    have hExp:Real.exp ((P:ℝ)*|(k i).im|)≤Real.exp η:=by
      apply Real.exp_le_exp.mpr
      simpa [mul_comm] using (le_div_iff₀ hPr).mp hki
    change ‖histLine P k i‖/(P:ℝ)≤actualHistAliasLineConstant432 η/(1+|d|)
    rw [h0,abs_zero,add_zero,div_one]
    apply (div_le_iff₀ hPr).mpr
    calc
      _≤(P:ℝ)*Real.exp η:=H.trans (mul_le_mul_of_nonneg_left hExp hPr.le)
      _≤_:=by
        unfold actualHistAliasLineConstant432
        nlinarith [mul_nonneg hPr.le
          (show 0≤(Real.exp η+1)/(Real.exp (-η/2)/6) by positivity)]
  · have hq:=actualHistQScaleLower432 k i
      (actualHistAliasRealUpper432 P hP p l i hx) η hk
    have hre:=actualHistAliasRealLower432 P hP p l i hx h0
    have hlow:(Real.exp (-η/2)/6)*(1+|d|)/(P:ℝ)≤‖histQ k i‖:=by
      calc
        _=(2*Real.exp (-η/2)/(3*Real.pi))*
          ((Real.pi/4)*(1+|d|)/(P:ℝ)):=by field_simp [Real.pi_ne_zero]; ring
        _≤_:= (mul_le_mul_of_nonneg_left hre (by positivity)).trans hq
    have hchain:histQ k i*histLine P k i=histQ p i:=by
      let off:=actualHistAliasOffset432 P l
      have hk':k=histScale P (actualHistoryMomentumTranslate432 p off):=by
        funext j
        have hoff : ((actualHistAliasOffset432 P l j : ℤ) : ℂ) =
            ((l j).val : ℂ) - (((P-1)/2 : ℕ) : ℂ) := by
          unfold actualHistAliasOffset432
          simp only [Int.cast_sub, Int.cast_natCast]
        simp only [k,histAliasMomentum,histScale,actualHistoryMomentumTranslate432,off,hoff]
      rw [hk',actualHistLineQChain432 P hPn,actualHistQPeriod432]
    have hprod:=congrArg norm hchain
    rw [norm_mul] at hprod
    have hbound:((Real.exp (-η/2)/6)*(1+|d|)/(P:ℝ))*‖histLine P k i‖≤Real.exp η+1:=
      (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans
        (hprod.le.trans (actualHistQUpper432 p i η hy))
    change ‖histLine P k i‖/(P:ℝ)≤actualHistAliasLineConstant432 η/(1+|d|)
    apply (div_le_div_iff₀ hPr hd).mpr
    have hmain:(1+|d|)*‖histLine P k i‖≤
        ((Real.exp η+1)/(Real.exp (-η/2)/6))*(P:ℝ):=by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).mpr
      have hb:((Real.exp (-η/2)/6)*(1+|d|)*‖histLine P k i‖)≤
          (Real.exp η+1)*(P:ℝ):=by
        apply (div_le_iff₀ hPr).mp
        calc
          _=((Real.exp (-η/2)/6)*(1+|d|)/(P:ℝ))*‖histLine P k i‖:=by ring
          _≤_:=hbound
      simpa [div_mul_eq_mul_div,mul_assoc,mul_comm,mul_left_comm] using hb
    calc
      _≤((Real.exp η+1)/(Real.exp (-η/2)/6))*(P:ℝ):=by simpa [mul_comm] using hmain
      _≤_:=by unfold actualHistAliasLineConstant432; nlinarith [mul_nonneg (Real.exp_pos η).le hPr.le]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAliasLineDecay432
