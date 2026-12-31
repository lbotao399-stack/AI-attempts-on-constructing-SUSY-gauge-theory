import SparseRunning.Mesh

/-! The exact solution on the positive ray gives geometric decay for every fixed positive log step. -/

noncomputable section

open Filter Topology Set Function
open LatticeDag.Flow SparseRunning
namespace AxialCurrent

variable {H : ℝ → ℂ}

theorem ray (s : ∀ r : ℝ, 0 < r → HasDerivAt H (6 / (r : ℂ) * H r) r)
    {r : ℝ} (hr : 0 < r) : H r = (r : ℂ) ^ 6 * H 1 := by
  let U := fun x : ℝ => H x / (x : ℂ)^6
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt U 0 x := by
    have nz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have p : HasDerivAt (fun z : ℂ => z ^ 6) (6 * (x : ℂ)^5) (x : ℂ) := by
      simpa using hasDerivAt_pow 6 (x : ℂ)
    refine ((s x hx).div p.comp_ofReal (pow_ne_zero _ nz)).congr_deriv ?_
    field_simp
    ring
  have e : U r = U 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv) hr (show (0:ℝ) < 1 from zero_lt_one)
  simpa [U,div_eq_iff (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr hr.ne')),mul_comm] using e

theorem radial_small (s : ∀ r : ℝ, 0 < r → HasDerivAt H (6 / (r : ℂ) * H r) r)
    {h : ℝ} (p : 0 < h) : Small (fun m => H (radius h m)) := by
  refine ⟨‖H 1‖,Real.exp (-h)^6,by positivity,pow_lt_one₀ (by positivity)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)) (by decide),fun n => ?_⟩
  have q : radius h n = Real.exp (-h) ^ n := by
    rw [radius, ← Real.exp_nat_mul,show h * -(n : ℝ) = n * -h by ring]
  change ‖H (radius h n)‖ ≤ _
  rw [ray s (radius_pos h n), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (radius_pos _ _).le,q,pow_right_comm,mul_comm]

end AxialCurrent

#print axioms AxialCurrent.ray
#print axioms AxialCurrent.radial_small
