import ActualOldNativeMfAliasProductBound432

/-! Exact nonprincipal low-order cancellation and the real
two L^-4 factors. Actual normalized incoming pole lower bound,
actual Ghat/regular Hscalar and local box powers are the named
source receipts, not arbitrary full T bounds. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeTNonprincipalDGScaled432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (d Q G u:ℝ)(hd:1≤d)(hQ:0≤Q)(hG:0≤G)(hu:0<u)
    (hDen:u*d^2/(step.L:ℝ)^2≤‖S.s (histAliasMomentum step.L p l)‖)
    (hGhat:∀i,‖S.Ghat (histAliasMomentum step.L p l) i‖≤G)
    (hQhat:∀i,‖histQ (histAliasMomentum step.L p l) i‖≤Q*d/(step.L:ℝ))
    (a:HistTwo)(b:Fin 4):
    ‖(histD1 (histAliasMomentum step.L p l)*Matrix.diagonal (S.Gmer (histAliasMomentum step.L p l))) a b‖≤
      (2*Q*G/u)*(step.L:ℝ):=by
  let L:ℝ:=step.L
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hd0:0<d:=by linarith
  let k:=histAliasMomentum step.L p l
  have hD:‖histD1 k a b‖≤2*Q*d/L:=by
    unfold histD1
    calc
      _≤∑j∈a.val,‖if a.val.erase j={b} then
        (-1:ℂ)^((a.val.filter (fun t=>t<j)).card)*histQ k j else 0‖:=norm_sum_le _ _
      _≤∑j∈a.val,Q*d/L:=by
        apply Finset.sum_le_sum
        intro j _
        split
        · rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          exact hQhat j
        · rw [norm_zero];positivity
      _=_:=by simp [a.property,nsmul_eq_mul];ring
  have hGm:‖S.Gmer k b‖≤G*L^2/(u*d^2):=by
    unfold ActualDiagonalPoleSplit.Gmer
    rw [norm_div]
    calc
      _≤G/‖S.s k‖:=div_le_div_of_nonneg_right (hGhat b) (norm_nonneg _)
      _≤G/(u*d^2/L^2):=div_le_div_of_nonneg_left hG (by positivity) hDen
      _=_:=by field_simp [hL.ne',hd0.ne',hu.ne'] <;> ring
  rw [Matrix.mul_diagonal,norm_mul]
  calc
    _≤(2*Q*d/L)*(G*L^2/(u*d^2)):=mul_le_mul hD hGm (norm_nonneg _) (by positivity)
    _=(2*Q*G/u)*L/d:=by field_simp [hL.ne',hd0.ne',hu.ne'] <;> ring
    _≤(2*Q*G/u)*L:=div_le_self (by positivity) hd

theorem actualOldNativeTNonprincipalRhoScaled432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (d B u v:ℝ)(hd:1≤d)(hB:0≤B)(hu:0<u)(hv:0<v)
    (hDen:u*d^2/(step.L:ℝ)^2≤‖S.s (histAliasMomentum step.L p l)‖)
    (hH:v≤‖actualRegularHscalar S (histAliasMomentum step.L p l)‖)
    (hBox:‖histLocalBoxPower step (histAliasMomentum step.L p l)‖≤
      B*actualHistAliasWeight432 step.L step.J l)
    (hBoxNeg:‖histLocalBoxPower step (-(histAliasMomentum step.L p l))‖≤
      B*actualHistAliasWeight432 step.L step.J l):
    ‖histLocalBoxPower step (histAliasMomentum step.L p l)*
       histLocalBoxPower step (-(histAliasMomentum step.L p l))/
        ((step.L:ℂ)^8*(S.s (histAliasMomentum step.L p l)^2*
          actualRegularHscalar S (histAliasMomentum step.L p l)))‖≤
      (B^2/(u^2*v))/(step.L:ℝ)^4*actualHistAliasWeight432 step.L step.J l:=by
  let L:ℝ:=step.L
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  let W:=actualHistAliasWeight432 step.L step.J l
  let k:=histAliasMomentum step.L p l
  have hW:0≤W:=by dsimp [W,actualHistAliasWeight432];positivity
  have hW1:W≤1:=by
    unfold W actualHistAliasWeight432
    apply Finset.prod_le_one
    · intro i _;positivity
    · intro i _
      exact pow_le_one₀ (by positivity) ((inv_le_one₀ (by positivity)).mpr (by linarith [abs_nonneg (actualHistAliasRealOffset432 step.L l i)]))
  have hd0:0<d:=by linarith
  have hd4:1≤d^4:=by nlinarith [pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hd 4]
  have hnum:‖histLocalBoxPower step k*histLocalBoxPower step (-k)‖≤B^2*W:=by
    rw [norm_mul]
    exact (mul_le_mul hBox hBoxNeg (norm_nonneg _) (by positivity)).trans
      (by calc
        (B*W)*(B*W)=B^2*(W*W):=by ring
        _≤B^2*W:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hW hW1) (by positivity))
  have hden:L^4*u^2*d^4*v≤‖(step.L:ℂ)^8*(S.s k^2*actualRegularHscalar S k)‖:=by
    rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,norm_pow]
    change L^4*u^2*d^4*v≤L^8*(‖S.s k‖^2*‖actualRegularHscalar S k‖)
    have hp:=pow_le_pow_left₀ (by positivity:u*d^2/L^2≥0) hDen 2
    calc
      _=L^8*((u*d^2/L^2)^2*v):=by field_simp [hL.ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul hp hH (by positivity) (by positivity)) (by positivity)
  rw [norm_div]
  change ‖histLocalBoxPower step k*histLocalBoxPower step (-k)‖ /
    ‖(step.L:ℂ)^8*(S.s k^2*actualRegularHscalar S k)‖≤_
  calc
    _≤B^2*W/‖(step.L:ℂ)^8*(S.s k^2*actualRegularHscalar S k)‖:=div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _≤B^2*W/(L^4*u^2*d^4*v):=div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _≤B^2*W/(L^4*u^2*v):=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hd4 (show 0≤L^4*u^2*v by positivity)]
    _=_:=by dsimp [L,W]; field_simp [show (step.L:ℝ)≠0 from hL.ne',hu.ne',hv.ne'] <;> ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTNonprincipalDGScaled432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTNonprincipalRhoScaled432
