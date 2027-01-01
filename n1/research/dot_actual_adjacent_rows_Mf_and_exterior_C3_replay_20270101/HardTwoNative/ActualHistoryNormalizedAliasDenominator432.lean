import ActualHistoryHardBaseAliasDenominator432
import ActualOrdinaryBareHistoryPole432

/-! Universal normalized Laplace pole at a true ordinary
nonprincipal alias. W is the ACTUAL inherited physical width,
either W=P_prior (ordinary-only) or W=2 P_prior (hard-two).
The W² cancellation is explicit, so this is a source for true
one-step A0/T, not an unrelated fixed-stage spectral bound. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistNormalizedAliasSlotSine432 (W P:ℕ)(hW:0<W)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)
    (hx:|(p i).re|≤3*Real.pi/2):
    ((actualHistAliasRealOffset432 P l i)^2+
      (if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/
      (144*((W:ℝ)*(P:ℝ))^2)≤
      4*Real.sin ((histScale W (histAliasMomentum P p l) i).re/2)^2:=by
  let d:=actualHistAliasRealOffset432 P l i
  let x:ℝ:=(histScale W (histAliasMomentum P p l) i).re
  have hWr:0<(W:ℝ):=by exact_mod_cast hW
  have hW1:1≤(W:ℝ):=by exact_mod_cast hW
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  by_cases hd:d=0
  · change (d^2+(if d=0 then 0 else 1:ℝ))/(144*((W:ℝ)*(P:ℝ))^2)≤4*Real.sin (x/2)^2
    simp [hd]
    positivity
  · have hxEq:x=(histAliasMomentum P p l i).re/(W:ℝ):=by
      simp [x,histScale,Complex.div_natCast_re]
    have hxU:|x|≤3*Real.pi/2:=by
      rw [hxEq,abs_div,abs_of_pos hWr]
      apply (div_le_iff₀ hWr).mpr
      exact (actualHistAliasRealUpper432 P hP p l i hx).trans (by nlinarith [Real.pi_pos])
    have hxL:(Real.pi/4)*(1+|d|)/((W:ℝ)*(P:ℝ))≤|x|:=by
      rw [hxEq,abs_div,abs_of_pos hWr]
      have h:=actualHistAliasRealLower432 P hP p l i hx hd
      change (Real.pi/4)*(1+|d|)/(P:ℝ) ≤ |(histAliasMomentum P p l i).re| at h
      calc
        _=((Real.pi/4)*(1+|d|)/(P:ℝ))/(W:ℝ):=by field_simp [hWr.ne',hPr.ne'] <;> ring
        _≤_:=div_le_div_of_nonneg_right h hWr.le
    have hsin:(1+|d|)/(12*((W:ℝ)*(P:ℝ)))≤|Real.sin (x/2)|:=by
      calc
        _=((Real.pi/4)*(1+|d|)/((W:ℝ)*(P:ℝ)))/(3*Real.pi):=by
          field_simp [Real.pi_ne_zero,hPr.ne',hWr.ne']; ring
        _≤|x|/(3*Real.pi):=div_le_div_of_nonneg_right hxL (by positivity)
        _≤_:=actualHistAbsSinLinearLower432 x hxU
    have hsq:=pow_le_pow_left₀ (by positivity : 0≤(1+|d|)/(12*((W:ℝ)*(P:ℝ)))) hsin 2
    rw [sq_abs] at hsq
    change (d^2+(if d=0 then 0 else 1:ℝ))/(144*((W:ℝ)*(P:ℝ))^2)≤4*Real.sin (x/2)^2
    rw [if_neg hd]
    calc
      _≤(1+|d|)^2/(144*((W:ℝ)*(P:ℝ))^2):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [sq_abs d,abs_nonneg d]
      _=((1+|d|)/(12*((W:ℝ)*(P:ℝ))))^2:=by ring
      _≤Real.sin (x/2)^2:=hsq
      _≤_:=by nlinarith [sq_nonneg (Real.sin (x/2))]

theorem actualHistNormalizedAliasSineSum432 (W P:ℕ)(hW:0<W)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2):
    (1+actualHistAliasSquare432 P l)/(144*((W:ℝ)*(P:ℝ))^2)≤
      ∑i:Fin 4,4*Real.sin ((histScale W (histAliasMomentum P p l) i).re/2)^2:=by
  classical
  obtain ⟨j,hj⟩:=actualHistNonprincipalOffsetExists432 P (by omega) l hl
  have hCount:(1:ℝ)≤∑i:Fin 4,(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ):=by
    calc
      _=(if actualHistAliasRealOffset432 P l j=0 then 0 else 1:ℝ):=by simp [hj]
      _≤_:=Finset.single_le_sum (f:=fun i:Fin 4=>(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ)) (fun i _=>by split <;> norm_num) (Finset.mem_univ j)
  calc
    _≤(actualHistAliasSquare432 P l+
        ∑i:Fin 4,(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/
        (144*((W:ℝ)*(P:ℝ))^2):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _=∑i:Fin 4,((actualHistAliasRealOffset432 P l i)^2+
        (if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/
        (144*((W:ℝ)*(P:ℝ))^2):=by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      rfl
    _≤_:=Finset.sum_le_sum (fun i _=>actualHistNormalizedAliasSlotSine432 W P hW hP p l i (hx i))

theorem actualHistNormalizedAliasDenominator432 (W P:ℕ)(hW:0<W)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2)≤
      ‖(W:ℂ)^2*histDelta (histScale W (histAliasMomentum P p l))‖:=by
  have hWr:0<(W:ℝ):=by exact_mod_cast hW
  have hW1:1≤(W:ℝ):=by exact_mod_cast hW
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  have hP1:1≤(P:ℝ):=by exact_mod_cast (show 1≤P by omega)
  let q:=histScale W (histAliasMomentum P p l)
  have him:∀i,|(q i).im|≤(1/100:ℝ)/((W:ℝ)*(P:ℝ)):=by
    intro i
    dsimp [q,histScale]
    rw [Complex.div_natCast_im,actualHistAliasImag432 P (by omega),abs_div,abs_of_pos hWr,
      abs_div,abs_of_pos hPr]
    calc
      _≤((1/100:ℝ)/(P:ℝ))/(W:ℝ):=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hy i) hPr.le) hWr.le
      _=_:=by field_simp [hWr.ne',hPr.ne'] <;> ring
  have hsmall:∀i,|(q i).im|≤1:=by
    intro i
    apply (him i).trans
    apply (div_le_iff₀ (by positivity : 0<(W:ℝ)*(P:ℝ))).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hW1) (sub_nonneg.mpr hP1)]
  have hErr:(∑i:Fin 4,2*(q i).im^2)≤(1/1250:ℝ)/((W:ℝ)*(P:ℝ))^2:=by
    calc
      _≤∑i:Fin 4,2*((1/100:ℝ)/((W:ℝ)*(P:ℝ)))^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (him i) 2) (by norm_num)
      _=_:=by simp [nsmul_eq_mul]; ring
  have hΔ:=actualHistDeltaRealLower432 q hsmall
  rw [Finset.sum_sub_distrib] at hΔ
  have hSin:=actualHistNormalizedAliasSineSum432 W P hW hP p l hl hx
  change (1+actualHistAliasSquare432 P l)/(144*((W:ℝ)*(P:ℝ))^2)≤
    ∑i:Fin 4,4*Real.sin ((q i).re/2)^2 at hSin
  have hD:0≤actualHistAliasSquare432 P l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hAbsorb:(1/1250:ℝ)/((W:ℝ)*(P:ℝ))^2≤
      (1+actualHistAliasSquare432 P l)/(288*((W:ℝ)*(P:ℝ))^2):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hD (sq_nonneg ((W:ℝ)*(P:ℝ)))]
  have hLow:(1+actualHistAliasSquare432 P l)/(288*((W:ℝ)*(P:ℝ))^2)≤(histDelta q).re:=by
    have he:(1+actualHistAliasSquare432 P l)/(144*((W:ℝ)*(P:ℝ))^2)=
      2*((1+actualHistAliasSquare432 P l)/(288*((W:ℝ)*(P:ℝ))^2)):=by ring
    linarith
  have hN:=hLow.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (histDelta q)))
  change _≤‖(W:ℂ)^2*histDelta q‖
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _=(W:ℝ)^2*((1+actualHistAliasSquare432 P l)/(288*((W:ℝ)*(P:ℝ))^2)):=by
      field_simp [hWr.ne',hPr.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left hN (by positivity)

/-- The true inherited hard-two history s= (2Pprior)^2 Δ(k/(2Pprior)).
No width factor depends on the current ordinary L. -/
theorem actualDiagonalHistoryOneStepAliasDenominator432
    (steps:List ActualOrdinaryHistoryStep)(L:ℕ)(hL:L%2=1)
    (p:HistMomentum)(l:HistAlias L)(hl:l≠histPrincipalAlias L (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1+actualHistAliasSquare432 L l)/(288*(L:ℝ)^2)≤
      ‖(actualDiagonalHistory steps).s (histAliasMomentum L p l)‖:=by
  let C:=actualHistCumulative432 steps
  have h:=actualDiagonalHistoryCumulativePrincipal432 steps
  have hW:0<2*C.width:=Nat.mul_pos (by decide) h.pos
  have he:∀k,(actualDiagonalHistory steps).s k=
      ((2*C.width:ℕ):ℂ)^2*histDelta (histScale (2*C.width) k):=by
    intro k
    rw [h.s]
    change (C.width:ℂ)^2*(4*histDelta (histScale 2 (histScale C.width k))) = _
    rw [actualHistScaleCompound432 2 C.width (by decide) h.pos]
    rw [show C.width*2=2*C.width by omega]
    push_cast
    ring
  rw [he]
  exact actualHistNormalizedAliasDenominator432 (2*C.width) L hW hL p l hl hx hy

/-- Same exact one-step pole estimate for author's ordinary-only
Wilson base, now width Pprior, not 2Pprior. -/
theorem actualOrdinaryBareHistoryOneStepAliasDenominator432
    (steps:List ActualOrdinaryHistoryStep)(L:ℕ)(hL:L%2=1)
    (p:HistMomentum)(l:HistAlias L)(hl:l≠histPrincipalAlias L (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1+actualHistAliasSquare432 L l)/(288*(L:ℝ)^2)≤
      ‖(actualOrdinaryBareDiagonalHistory432 steps).s (histAliasMomentum L p l)‖:=by
  let C:=actualHistCumulative432 steps
  have h:=actualOrdinaryBareCumulativePrincipal432 steps
  rw [h.s]
  exact actualHistNormalizedAliasDenominator432 C.width L h.pos hL p l hl hx hy

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistNormalizedAliasDenominator432
