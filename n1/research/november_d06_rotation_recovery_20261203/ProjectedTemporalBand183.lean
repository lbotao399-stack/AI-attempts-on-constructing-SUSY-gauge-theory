import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Finite algebraic and ordered-sum interfaces only.
   No Wilson transfer, Gaussian limit or analytic window estimate is axiomatized. -/
namespace D06ProjectedTemporalBand183
open scoped BigOperators

theorem transported_second_product (a b ap bp am bm : ℚ) :
    2*a*b-ap*bp-am*bm =
      (2*a-ap-am)*b+a*(2*b-bp-bm)-(ap-a)*(bp-b)-(am-a)*(bm-b) := by ring

theorem weighted_dual_retains_profile (s sp sm G Gp Gm : ℚ) :
    2*s*G-sp*Gp-sm*Gm =
      s*(2*G-Gp-Gm)-(sp-s)*Gp-(sm-s)*Gm := by ring

theorem anchored_threshold {ι : Type*} (S : Finset ι) (w q : ι → ℚ)
    (r : ℚ) (j : ℕ) (hr : 0 ≤ r)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hq : ∀ i ∈ S, r ≤ q i) :
    r^j * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, q i ^ j * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hq i hi) _) (hw i hi)

theorem threshold_divide {v μ k : ℚ} (hk : 0 < k) (h : k*μ ≤ v) :
    μ ≤ v/k := by
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using h

theorem finite_layer_three (u v w A B C : ℚ) :
    u*A+v*B+w*C = (u-v)*A+(v-w)*(A+B)+w*(A+B+C) := by ring

theorem inclusive_cutoff_atom (e m q : ℚ) : e*m+(q-e)*m=q*m := by ring

theorem adjoint_force_exact (f df p : ℚ) (h : p = -df/2) :
    -(2*f*df)=8*p+4*(f-2)*p := by rw [h]; ring

theorem cubic_witness :
    (8:ℚ)*((-24)*4+0*(-1)+(-32)*(-1)+24*0+0*1+16*1) = -384 := by norm_num

#print axioms transported_second_product
#print axioms weighted_dual_retains_profile
#print axioms anchored_threshold
#print axioms threshold_divide
#print axioms finite_layer_three
#print axioms inclusive_cutoff_atom
#print axioms adjoint_force_exact
#print axioms cubic_witness
end D06ProjectedTemporalBand183
