import ActualOldFourierLiftRealGeometricSum432

/-! Explicit real exponential Fourier moment supplier for
actual free corrector and free ends. Only scalar strip
amplitude and positive gap are inputs, not a separate
Summable/path budget assumption. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

def actualOldLiftWeightedExponential432(C σ w b:ℝ)(z:LiftVector):ℝ:=
  C*Real.exp (-σ*(actualOldLiftNormOne432 z:ℝ))*
    Real.exp (w*((actualOldLiftNormOne432 z:ℝ)+b))

theorem actualOldLiftWeightedExponentialEq432(C σ w b:ℝ)(z:LiftVector):
    actualOldLiftWeightedExponential432 C σ w b z=
      (C*Real.exp(w*b))*Real.exp (-(σ-w)*(actualOldLiftNormOne432 z:ℝ)):=by
  unfold actualOldLiftWeightedExponential432
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
  congr 1
  ring

theorem actualOldLiftWeightedExponentialSummable432(C σ w b:ℝ)(hσ:0<σ-w):
    Summable(actualOldLiftWeightedExponential432 C σ w b):=by
  simp_rw [actualOldLiftWeightedExponentialEq432]
  exact (actualOldLiftExpGeometricSummable432 (σ-w) hσ).mul_left _

theorem actualOldLiftWeightedExponentialSum432(C σ w b:ℝ)(hσ:0<σ-w):
    (∑'z:LiftVector,actualOldLiftWeightedExponential432 C σ w b z)=
      C*Real.exp(w*b)*
        ((1+Real.exp(-(σ-w)))/(1-Real.exp(-(σ-w))))^4:=by
  simp_rw [actualOldLiftWeightedExponentialEq432]
  rw [tsum_mul_left,actualOldLiftExpGeometricSum432 (σ-w) hσ]

theorem actualOldOneMinusExpNegLower432(t:ℝ)(ht:0≤t):
    t/Real.exp t≤1-Real.exp(-t):=by
  rw [Real.exp_neg]
  have h:=Real.add_one_le_exp t
  have hp:=Real.exp_pos t
  apply (div_le_iff₀ hp).2
  rw [sub_mul,one_mul,inv_mul_cancel₀ hp.ne']
  linarith

theorem actualOldScaledExpRatioBound432(c L:ℝ)(hc:0<c)(hL:1≤L):
    (1+Real.exp (-(c/L^2)))/(1-Real.exp (-(c/L^2)))≤
      (2*Real.exp c/c)*L^2:=by
  have hL0:0<L:=by linarith
  let t:=c/L^2
  have ht:0<t:=by positivity
  have htC:t≤c:=by
    apply (div_le_iff₀ (sq_pos_of_pos hL0)).2
    nlinarith
  have hlow:=actualOldOneMinusExpNegLower432 t ht.le
  have hden:0<1-Real.exp(-t):=by
    have hh:Real.exp(-t)<1:=by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    linarith
  have hsmall:Real.exp(-t)≤1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (neg_nonpos.mpr ht.le)
  have ht':Real.exp t≤Real.exp c:=Real.exp_le_exp.mpr htC
  have hdiv: t/Real.exp c≤1-Real.exp(-t):=
    (div_le_div_of_nonneg_left ht.le (Real.exp_pos _) ht').trans hlow
  calc
    _≤2/(1-Real.exp(-t)):=div_le_div_of_nonneg_right (by linarith) hden.le
    _≤2/(t/Real.exp c):=div_le_div_of_nonneg_left (by norm_num) (by positivity) hdiv
    _=_:=by dsimp [t];field_simp [hc.ne',hL0.ne',Real.exp_ne_zero];ring

theorem actualOldScaledExpLiftSumBound432(c L:ℝ)(hc:0<c)(hL:1≤L):
    (∑'z:LiftVector,Real.exp (-(c/L^2)*(actualOldLiftNormOne432 z:ℝ)))≤
      (2*Real.exp c/c)^4*L^8:=by
  have hδ:0<c/L^2:=by positivity
  rw [actualOldLiftExpGeometricSum432 _ hδ]
  have h:=actualOldScaledExpRatioBound432 c L hc hL
  have h0:0≤(1+Real.exp (-(c/L^2)))/(1-Real.exp (-(c/L^2))):=by
    have hh:Real.exp (-(c/L^2))<1:=by
      rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hδ)
    positivity
  exact (pow_le_pow_left₀ h0 h 4).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
