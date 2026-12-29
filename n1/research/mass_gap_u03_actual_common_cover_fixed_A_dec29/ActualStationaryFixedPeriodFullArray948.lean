import XuGap.ActualStationaryFixedPeriodPrice948

/-! The original fixed-A comparison controls the actual signed
array H and separately extracted per-site scalar D. No scalar
is iterated as if it were a rooted array. Both are bounded by
one deterministic winding tail through the complete backward
comparison, only H recurs at the next level. -/
noncomputable section
namespace XuGap.ActualStationaryFixedPeriodFullArray948
open XuGap.ActualStationaryFixedPeriodPrice948
open scoped BigOperators

theorem actual_fixed_A_full_array (H D T G:ℕ→ℝ) (c:ℝ) (hc:0<c)
    (hT:1≤T 0) (hg:∀j,2*T j≤T (j+1)) (hG:∀j,0≤G j)
    (hprice:∀j,G j≤Real.exp (c*T j/8))
    (hD:∀j,0≤D j) (N:ℕ) (hN:H N+D N≤0)
    (hstep:∀j<N,H j+D j≤G j*(H (j+1)+Real.exp (-c*T j))):
    H 0+D 0≤Real.exp (-(3*c/4)*T 0)/(1-Real.exp (-(3*c/4))):=by
  let R(j:ℕ):ℝ:=H j+D j
  have hR:∀j<N,R j≤G j*(R (j+1)+Real.exp (-c*T j)):=by
    intro j hj
    apply (hstep j hj).trans
    exact mul_le_mul_of_nonneg_left (add_le_add_right (le_add_of_nonneg_right (hD (j+1))) _) (hG j)
  exact actual_fixed_A_bound R T G c hc hT hg hG hprice N hN hR

end XuGap.ActualStationaryFixedPeriodFullArray948
end
#print axioms XuGap.ActualStationaryFixedPeriodFullArray948.actual_fixed_A_full_array
