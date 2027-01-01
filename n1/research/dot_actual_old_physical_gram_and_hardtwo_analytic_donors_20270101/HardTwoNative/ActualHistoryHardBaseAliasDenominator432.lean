import ActualHistoryDeltaQuadraticImag432
import ActualHistoryCenteredAliasGeometry432

/-! The actual special hard2 normalized denominator evaluated
at a nonprincipal cumulative odd ordinary alias. The quadratic
imaginary error stays P^-2, as required by before-L estimates. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistAliasSquare432 (P:ℕ)(l:HistAlias P):ℝ:=
  ∑i:Fin 4,(actualHistAliasRealOffset432 P l i)^2

theorem actualHistHardAliasHalfRe432 (P:ℕ)(p:HistMomentum)(l:HistAlias P)(i:Fin 4):
    (histScale 2 (histAliasMomentum P p l) i).re=(histAliasMomentum P p l i).re/2:=by
  norm_num [histScale,Complex.div_natCast_re]

theorem actualHistHardAliasHalfIm432 (P:ℕ)(p:HistMomentum)(l:HistAlias P)(i:Fin 4):
    (histScale 2 (histAliasMomentum P p l) i).im=(histAliasMomentum P p l i).im/2:=by
  norm_num [histScale,Complex.div_natCast_im]

theorem actualHistHardAliasSlotSine432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)
    (hx:|(p i).re|≤3*Real.pi/2):
    ((actualHistAliasRealOffset432 P l i)^2+
      (if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/(144*(P:ℝ)^2)≤
      4*Real.sin ((histScale 2 (histAliasMomentum P p l) i).re/2)^2:=by
  let d:=actualHistAliasRealOffset432 P l i
  let x:ℝ:=(histScale 2 (histAliasMomentum P p l) i).re
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  by_cases hd:d=0
  · change (d^2+(if d=0 then 0 else 1:ℝ))/(144*(P:ℝ)^2)≤4*Real.sin (x/2)^2
    simp [hd]
    positivity
  · have hxU:|x|≤3*Real.pi/2:=by
      dsimp [x]
      rw [actualHistHardAliasHalfRe432,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      linarith [actualHistAliasRealUpper432 P hP p l i hx,Real.pi_pos]
    have hxL:(Real.pi/8)*(1+|d|)/(P:ℝ)≤|x|:=by
      dsimp [x,d]
      rw [actualHistHardAliasHalfRe432,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have h:=actualHistAliasRealLower432 P hP p l i hx hd
      have h' : (Real.pi/4 * (1+|actualHistAliasRealOffset432 P l i|)/(P:ℝ))/2 ≤ |(histAliasMomentum P p l i).re|/2:=div_le_div_of_nonneg_right h (by norm_num)
      convert h' using 1 <;> ring
    have hsin:(1+|d|)/(24*(P:ℝ))≤|Real.sin (x/2)|:=by
      calc
        _=((Real.pi/8)*(1+|d|)/(P:ℝ))/(3*Real.pi):=by field_simp [Real.pi_ne_zero,hPr.ne']; ring
        _≤|x|/(3*Real.pi):=div_le_div_of_nonneg_right hxL (by positivity)
        _≤_:=actualHistAbsSinLinearLower432 x hxU
    have hsq:=pow_le_pow_left₀ (by positivity : 0≤(1+|d|)/(24*(P:ℝ))) hsin 2
    rw [sq_abs] at hsq
    change (d^2+(if d=0 then 0 else 1:ℝ))/(144*(P:ℝ)^2)≤4*Real.sin (x/2)^2
    rw [if_neg hd]
    calc
      _≤(1+|d|)^2/(144*(P:ℝ)^2):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [sq_abs d,abs_nonneg d]
      _=4*((1+|d|)/(24*(P:ℝ)))^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hsq (by norm_num)

theorem actualHistNonprincipalOffsetExists432 (P:ℕ)(hP:0<P)(l:HistAlias P)
    (hl:l≠histPrincipalAlias P hP):
    ∃i,actualHistAliasRealOffset432 P l i≠0:=by
  by_contra h
  push_neg at h
  apply hl
  funext i
  apply Fin.ext
  have hi:=h i
  unfold actualHistAliasRealOffset432 actualHistAliasOffset432 at hi
  have hz:((l i).val:ℤ)-(((P-1)/2:ℕ):ℤ)=0:=by exact_mod_cast hi
  simp [histPrincipalAlias]
  omega

theorem actualHistHardNonprincipalSineSum432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2):
    (1+actualHistAliasSquare432 P l)/(144*(P:ℝ)^2)≤
      ∑i:Fin 4,4*Real.sin ((histScale 2 (histAliasMomentum P p l) i).re/2)^2:=by
  classical
  obtain ⟨j,hj⟩:=actualHistNonprincipalOffsetExists432 P (by omega) l hl
  have hCount:(1:ℝ)≤∑i:Fin 4,(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ):=by
    calc
      _=(if actualHistAliasRealOffset432 P l j=0 then 0 else 1:ℝ):=by simp [hj]
      _≤_:=Finset.single_le_sum (f:=fun i:Fin 4=>(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ)) (fun i _=>by split <;> norm_num) (Finset.mem_univ j)
  calc
    _≤(actualHistAliasSquare432 P l+
        ∑i:Fin 4,(if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/(144*(P:ℝ)^2):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _=∑i:Fin 4,((actualHistAliasRealOffset432 P l i)^2+
        (if actualHistAliasRealOffset432 P l i=0 then 0 else 1:ℝ))/(144*(P:ℝ)^2):=by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      rfl
    _≤_:=Finset.sum_le_sum (fun i _=>actualHistHardAliasSlotSine432 P hP p l i (hx i))

/-- Uniform actual hard-base pole denominator on ordinary
nonprincipal aliases, with actual 1/(1+|l|²) scaling. -/
theorem actualHistHardNonprincipalDenominator432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(hl:l≠histPrincipalAlias P (by omega))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)≤
      ‖actualHardTwoPoleSplit.s (histAliasMomentum P p l)‖:=by
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  let k:=histAliasMomentum P p l
  let q:=histScale 2 k
  have hq:∀i,|(q i).im|≤(1/100:ℝ)/(2*(P:ℝ)):=by
    intro i
    dsimp [q,k]
    rw [actualHistHardAliasHalfIm432,actualHistAliasImag432 P (by omega),
      abs_div,abs_div,abs_of_pos hPr,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _≤((1/100:ℝ)/(P:ℝ))/2:=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hy i) hPr.le) (by norm_num)
      _=_:=by ring
  have hSmall:∀i,|(q i).im|≤1:=by
    intro i
    apply (hq i).trans
    apply (div_le_iff₀ (by positivity : 0<2*(P:ℝ))).mpr
    linarith
  have hErr:(∑i:Fin 4,2*(q i).im^2)≤(1/5000:ℝ)/(P:ℝ)^2:=by
    calc
      _≤∑i:Fin 4,2*((1/100:ℝ)/(2*(P:ℝ)))^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hq i) 2) (by norm_num)
      _=_:=by simp [nsmul_eq_mul]; ring
  have hΔ:=actualHistDeltaRealLower432 q hSmall
  rw [Finset.sum_sub_distrib] at hΔ
  have hSin:=actualHistHardNonprincipalSineSum432 P hP p l hl hx
  change (1+actualHistAliasSquare432 P l)/(144*(P:ℝ)^2)≤
    ∑i:Fin 4,4*Real.sin ((q i).re/2)^2 at hSin
  have hD:0≤actualHistAliasSquare432 P l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hLin: (1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2)≤(histDelta q).re:=by
    have hAbsorb:(1/5000:ℝ)/(P:ℝ)^2≤
        (1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg hD (sq_nonneg (P:ℝ))]
    have hHalf:(1+actualHistAliasSquare432 P l)/(144*(P:ℝ)^2)=
        2*((1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2)):=by ring
    linarith
  change (1+actualHistAliasSquare432 P l)/(72*(P:ℝ)^2)≤‖(4:ℂ)*histDelta q‖
  rw [norm_mul]
  norm_num
  calc
    _=4*((1+actualHistAliasSquare432 P l)/(288*(P:ℝ)^2)):=by ring
    _≤4*(histDelta q).re:=mul_le_mul_of_nonneg_left hLin (by norm_num)
    _≤_:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (by norm_num)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistHardNonprincipalDenominator432
