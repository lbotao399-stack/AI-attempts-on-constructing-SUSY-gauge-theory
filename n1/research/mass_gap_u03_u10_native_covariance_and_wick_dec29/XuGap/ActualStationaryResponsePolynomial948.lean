import XuGap.ActualStationaryResponseProduct948
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-! A one-loop-size genuine relative loss 1+q/(j+1) in the actual
coarse-to-fine quotient response costs polynomial, not exponential,
when multiplied through any finite depth. This exact estimate is
conditional on the physical original step derivative. -/
noncomputable section
namespace XuGap.ActualStationaryResponsePolynomial948

theorem response_one_step (j q:ℕ):
    (1+(q:ℝ)/((j:ℝ)+1))*((j:ℝ)+1)^q≤((j:ℝ)+2)^q:=by
  have hj:0<(j:ℝ)+1:=by positivity
  have h:=one_add_mul_le_pow (a:=(((j:ℝ)+1)⁻¹)) (by linarith [inv_nonneg.mpr hj.le] : (-2:ℝ)≤((j:ℝ)+1)⁻¹) q
  have h1:(1+(q:ℝ)/((j:ℝ)+1))≤(((j:ℝ)+2)/((j:ℝ)+1))^q:=by
    rw [show ((j:ℝ)+2)/((j:ℝ)+1)=1+((j:ℝ)+1)⁻¹ by field_simp;ring]
    simpa only [div_eq_mul_inv] using h
  calc
    _≤(((j:ℝ)+2)/((j:ℝ)+1))^q*((j:ℝ)+1)^q:=mul_le_mul_of_nonneg_right h1 (pow_nonneg hj.le _)
    _=_:=by rw [←mul_pow,div_mul_cancel₀ _ hj.ne']

theorem response_product_polynomial (D:ℕ→ℝ) (b:ℝ) (q:ℕ)
    (hb:0≤b) (hD:0≤D 0)
    (hstep:∀ j,D (j+1)≤b*(1+(q:ℝ)/((j:ℝ)+1))*D j) (N:ℕ):
    D N≤D 0*b^N*((N:ℝ)+1)^q:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    have h1:0≤b*(1+(q:ℝ)/((N:ℝ)+1)):=by positivity
    calc
      _≤b*(1+(q:ℝ)/((N:ℝ)+1))*D N:=hstep N
      _≤b*(1+(q:ℝ)/((N:ℝ)+1))*(D 0*b^N*((N:ℝ)+1)^q):=
        mul_le_mul_of_nonneg_left ih h1
      _=D 0*b^(N+1)*((1+(q:ℝ)/((N:ℝ)+1))*((N:ℝ)+1)^q):=by rw [pow_succ];ring
      _≤D 0*b^(N+1)*((N:ℝ)+2)^q:=
        mul_le_mul_of_nonneg_left (response_one_step N q) (mul_nonneg hD (pow_nonneg hb _))
      _=_:=by push_cast;ring

end XuGap.ActualStationaryResponsePolynomial948
end
#print axioms XuGap.ActualStationaryResponsePolynomial948.response_one_step
#print axioms XuGap.ActualStationaryResponsePolynomial948.response_product_polynomial

