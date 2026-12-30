import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic
namespace XuGap.NativeSchwartz

/-- Original (11.5) actual one compulsory owner's retained energy price.
The annular loss and all logarithmic normalization charges use separate
fixed quarters of the SAME owner seed reserve. -/
theorem originalSelectedOwnerDelayPrice851 (a y g S t c δ annulus overhead m : ℝ)
    (hy : 0<y) (ha : y/2≤a) (hg : g^2=1/y) (ht : t=g*S)
    (hc : 0≤c-δ) (hm : 0≤m)
    (hannulus : annulus≤(c-δ)*t^2*m/4)
    (hoverhead : overhead≤a*(c-δ)*t^2*m/4) :
    Real.exp (-a*((c-δ)*t^2*m-annulus)+overhead) ≤
      Real.exp (-(c-δ)*S^2*m/4) := by
  have ha0 : 0≤a := by linarith
  have hAT := mul_le_mul_of_nonneg_left hannulus ha0
  have htS : t^2=S^2/y := by rw [ht,mul_pow,hg]; ring
  have hA : S^2/2≤a*t^2 := by
    rw [htS]
    calc
      _=(y/2)*(S^2/y) := by field_simp; ring
      _≤_ := mul_le_mul_of_nonneg_right ha (div_nonneg (sq_nonneg _) hy.le)
  have hB := mul_le_mul_of_nonneg_left hA (mul_nonneg hc hm)
  apply Real.exp_le_exp.mpr
  nlinarith only [hAT,hoverhead,hB]

#print axioms originalSelectedOwnerDelayPrice851
end XuGap.NativeSchwartz
