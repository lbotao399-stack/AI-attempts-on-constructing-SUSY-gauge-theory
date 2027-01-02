import TargetLocalNoise.Level

/-! The actual scale functions of Components on the positive branch. No approximation of the buffer by a real variable is needed. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {x y u : ℝ}
def buffer (x : ℝ) : ℕ := ⌈(Real.log x)^2⌉₊

def spanAt (y : ℝ) : ℝ := Real.exp ((Real.log (Real.log y))^2)

def widthAt (y : ℝ) : ℝ := (Real.sqrt y)⁻¹ * spanAt y

def errorAt (y : ℝ) := widthAt y + (spanAt y)⁻¹

theorem window_bound (h : 1 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ Real.log y) :
    1+(buffer x:ℝ) ≤ 3*Real.exp (2*Real.log (Real.log y)) := by
  have h0 : 0 < x := lt_of_lt_of_le zero_lt_one h
  have hx := Real.log_nonneg h
  have h1 := Real.log_le_log h0 hxy
  have h2 : (buffer x:ℝ) ≤ (Real.log x)^2+1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  rw [two_mul, Real.exp_add,Real.exp_log (by linarith)]
  nlinarith [pow_le_pow_left₀ hx h1 2]

theorem exponent_gap (hu : 24 ≤ u) : 4*u^2 ≤ Real.exp u := by
  have ht := Real.pow_div_factorial_le_exp u (by linarith) 3
  norm_num [Nat.factorial] at ht
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

theorem span_sq (hp : 0 < y) (hy : 1 ≤ Real.log y) (hu : 24 ≤ Real.log (Real.log y)) :
    (spanAt y)^2 ≤ Real.sqrt y := by
  have hl : 0 < Real.log y := by linarith
  apply Real.le_sqrt_of_sq_le
  conv_rhs => rw [← Real.exp_log hp]
  unfold spanAt
  rw [← pow_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  have e := exponent_gap hu
  rw [Real.exp_log hl] at e
  norm_num
  linarith

end
end TargetLocalNoise

#print axioms TargetLocalNoise.buffer
#print axioms TargetLocalNoise.spanAt
#print axioms TargetLocalNoise.widthAt
#print axioms TargetLocalNoise.errorAt
#print axioms TargetLocalNoise.window_bound
#print axioms TargetLocalNoise.exponent_gap
#print axioms TargetLocalNoise.span_sq
