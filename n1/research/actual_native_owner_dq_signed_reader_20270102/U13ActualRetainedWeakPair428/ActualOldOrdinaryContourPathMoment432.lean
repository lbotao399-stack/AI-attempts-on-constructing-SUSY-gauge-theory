import ActualOldOrdinaryContourScaledScalarPrice432
/-! Exact spare exponential buys any fixed integer physical path
length moment at a≤η/(4L³), using the original same weight at the
larger a' = a+η/(4L³). No period factor or new path labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
set_option maxHeartbeats 1200000
theorem actualOldOrdinaryContourPathMoment432(η L a:ℝ)(hη:0<η)(hL:1≤L)(ha:0≤a)
    (n j:ℕ):
    (n:ℝ)^j*Real.exp (a*n)≤
      (4*(j+1:ℝ)/η)^j*L^(3*j)*Real.exp ((a+η/(4*L^3))*n):=by
  let δ:=η/(4*L^3)
  let b:ℝ:=δ/(j+1:ℝ)
  have hL0:0<L:=by linarith
  have hj:0<(j+1:ℝ):=by positivity
  have hδ:0<δ:=by unfold δ;positivity
  have hb:0<b:=by unfold b;positivity
  have hn:0≤(n:ℝ):=by positivity
  have hsmall:(n:ℝ)≤b⁻¹*Real.exp (b*n):=by
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hb).2
    have h:=Real.add_one_le_exp (b*n)
    nlinarith
  have hpow:(n:ℝ)^j≤(b⁻¹)^j*Real.exp (b*n)^j:=by
    rw [←mul_pow]
    exact pow_le_pow_left₀ hn hsmall j
  have he:Real.exp (b*n)^j≤Real.exp (δ*n):=by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h:(j:ℝ)*b≤δ:=by
      dsimp [b]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hj).2
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h hn]
  have hcoeff:(b⁻¹)^j=(4*(j+1:ℝ)/η)^j*L^(3*j):=by
    have hb':b⁻¹=(4*(j+1:ℝ)/η)*L^3:=by
      dsimp [b,δ]
      field_simp [hη.ne',hL0.ne',hj.ne'] <;> ring
    rw [hb',mul_pow,pow_mul]
  calc
    _≤((b⁻¹)^j*Real.exp (b*n)^j)*Real.exp (a*n):=mul_le_mul_of_nonneg_right hpow (by positivity)
    _≤((b⁻¹)^j*Real.exp (δ*n))*Real.exp (a*n):=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _=_:=by rw [hcoeff,mul_assoc,←Real.exp_add];congr 2;dsimp [δ];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryContourPathMoment432
