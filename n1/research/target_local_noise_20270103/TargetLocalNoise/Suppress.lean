import TargetLocalNoise.Schedule

/-! For any two fixed exponents, the exact scale error absorbs the first polynomial and leaves the second inverse logarithmic power. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {x y u : ℝ}
theorem error_bound (hp : 0 < y) (hy : 1 ≤ Real.log y) (hu : 24 ≤ Real.log (Real.log y)) :
    0 ≤ errorAt y ∧ errorAt y ≤ 2 * (spanAt y)⁻¹ := by
  have hs : 0 < spanAt y := Real.exp_pos _
  have e : widthAt y ≤ (spanAt y)⁻¹ := by
    rw [widthAt,inv_mul_eq_div,← one_div, div_le_div_iff₀ (by positivity) hs,one_mul,← sq]
    exact span_sq hp hy hu
  unfold errorAt
  exact ⟨add_nonneg (by unfold widthAt; positivity) (by positivity),by linarith⟩

theorem buffer_power (h : 1 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ Real.log y) (n : ℕ) :
    (1+(buffer x:ℝ))^n ≤ (3:ℝ)^n * Real.exp (2*n*Real.log (Real.log y)) := by
  refine (pow_le_pow_left₀ (by positivity) (window_bound h hxy hy) n).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]
  ring_nf

theorem suppress (h : 1 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ Real.log y)
    (hu : 24 ≤ Real.log (Real.log y)) (n d : ℕ)
    (hn : 2*(n:ℝ)+d ≤ Real.log (Real.log y)) :
    errorAt y * (1+(buffer x:ℝ))^n ≤ 2*3^n / (Real.log y)^d := by
  have ly : 0 < Real.log y := by linarith
  obtain ⟨he,hb⟩ := error_bound (by linarith) hy hu
  refine (mul_le_mul hb (buffer_power h hxy hy n) (by positivity) (he.trans hb)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hu' : 0 ≤ Real.log (Real.log y) := by linarith
  have e : (spanAt y)⁻¹ * Real.exp (2*n*Real.log (Real.log y)) * (Real.log y)^d ≤ 1 := by
    have k : (Real.log y)^d = Real.exp (d*Real.log (Real.log y)) := by
      rw [Real.exp_nat_mul, Real.exp_log ly]
    rw [k,spanAt,← Real.exp_neg,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_right hn hu']
  convert mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2*3^n by positivity) using 1 <;> ring

end
end TargetLocalNoise

#print axioms TargetLocalNoise.error_bound
#print axioms TargetLocalNoise.buffer_power
#print axioms TargetLocalNoise.suppress
