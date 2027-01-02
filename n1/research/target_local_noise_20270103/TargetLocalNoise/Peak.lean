import TargetLocalNoise.Gaussian

/-! An adaptive witness in a deterministic finite list costs a logarithmic threshold. The selected coordinate does not need to be measurable. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*}
open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] {G : I → Ω → ℝ}
variable {m v t b : ℝ}
def peak (G : I → Ω → ℝ) (b t : ℝ) (w : Ω) :=
  Real.exp (t*(1-b)) * ∑ i, paired (G i w) t

theorem peak_nonneg (G : I → Ω → ℝ) (b t : ℝ) (w : Ω) : 0 ≤ peak G b t w :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _ => pair_nonneg _ _))

theorem peak_one (G : I → Ω → ℝ) (b t : ℝ) (w : Ω) (i : I) :
    Real.exp (t*(1+|G i w|-b)) ≤ peak G b t w := by
  unfold peak
  rw [show t*(1+|G i w|-b) = t*(1-b) + t*|G i w| from by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    ((pair_dom _).trans (Finset.single_le_sum (f:=fun j => paired (G j w) t)
      (fun _ _ => pair_nonneg _ _) (Finset.mem_univ i))) (Real.exp_pos _).le

theorem power_price (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (ht : 1 ≤ t)
    {p : ℝ} (hp : Real.exp (t*(x-b)) ≤ p) :
    x^n ≤ (2*b)^n + (2^n * n.factorial : ℝ) * p := by
  have e := (Real.exp_pos _).le.trans hp
  rcases le_or_gt x (2*b) with h|h
  · exact (pow_le_pow_left₀ hx h _).trans (le_add_of_nonneg_right (by positivity))
  have u : x ≤ 2*(t*(x-b)) := by nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ x-b by linarith)]
  refine (pow_le_pow_left₀ hx u n).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [mul_pow,mul_assoc]
  have v := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ t*(x-b)) n
  exact mul_le_mul_of_nonneg_left
    (((div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp (v.trans hp)).trans_eq (mul_comm _ _))
    (by positivity)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.peak
#print axioms TargetLocalNoise.peak_nonneg
#print axioms TargetLocalNoise.peak_one
#print axioms TargetLocalNoise.power_price
