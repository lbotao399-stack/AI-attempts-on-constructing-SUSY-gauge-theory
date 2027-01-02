import TargetThinPolynomials.Slow

/-! Two spectra, both normalized at one. The first has no varying factor and the second has only kernel factors. We divide their average by the value at zero. -/

namespace TargetThinOrders
noncomputable section
open Filter Polynomial TargetThinPolynomials
open scoped Topology
def mixture (n : ℕ) : ℝ[X] :=
  1 + C (Real.exp ((n : ℝ)^2)) * X ^ (2*(n+1))

theorem mixture_eval (n : ℕ) (t : ℝ) :
    (mixture n).eval t = 1 + Real.exp ((n : ℝ)^2) * t^(2*(n+1)) := by
  simp [mixture]

theorem mixture_ratio (n : ℕ) (t : ℝ) :
    let w := (1 + Real.exp ((n : ℝ)^2))⁻¹
    0 < w ∧ w < 1 ∧ (mixture n).eval t = (w + (1 - w) * t^(2*(n+1))) / w := by
  let l := Real.exp ((n : ℝ)^2)
  have hl : 0 < l := Real.exp_pos _
  rw [mixture_eval]
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
  dsimp [l] at *
  field_simp
  ring

theorem fixed_slow (j : ℕ) :
    slow (fun n => (n : ℝ)) (fun n => (mixture n).coeff j) := by
  have h := slow.const tendsto_natCast_atTop_atTop ((1 : ℝ[X]).coeff j)
  intro ε he
  filter_upwards [eventually_gt_atTop j,h ε he] with n hn h'
  have hj : j ≠ 2*(n+1) := by omega
  simpa [mixture,coeff_C_mul_X_pow,hj,Ne.symm hj] using h'

end
end TargetThinOrders

#print axioms TargetThinOrders.mixture
#print axioms TargetThinOrders.mixture_eval
#print axioms TargetThinOrders.mixture_ratio
#print axioms TargetThinOrders.fixed_slow
