import LiftTest

/-! Selection of the nonnegative real square root for the oriented massless weight. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace Actual1655.EvenFlux

theorem positive_root (p : ℝ → ℂ) (c : ℂ) (nz : c ≠ 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), (p t).im = 0 ∧ 0 ≤ (p t).re)
    (hs : Tendsto (fun t => (p t)^2) (𝓝[≠] 0) (𝓝 c)) :
    0 < Real.sqrt ‖c‖ ∧ Tendsto p (𝓝[≠] 0) (𝓝 ((Real.sqrt ‖c‖ : ℝ) : ℂ)) := by
  refine ⟨Real.sqrt_pos.mpr (norm_pos_iff.mpr nz),?_⟩
  have r := (Real.continuous_sqrt.tendsto _).comp hs.norm
  refine ((Complex.continuous_ofReal.tendsto _).comp r).congr' ?_
  filter_upwards [h] with t ht
  change ((Real.sqrt ‖p t ^ 2‖ : ℝ) : ℂ) = p t
  rw [norm_pow,Real.sqrt_sq (norm_nonneg _)]
  have e : p t = ((p t).re : ℂ) := by
    apply Complex.ext <;> simp [ht.1]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.2]

theorem scaled_nonneg (p : ℂ) (t : ℝ) (hp : p.im = 0 ∧ 0 ≤ p.re) :
    (((t:ℂ)^4)⁻¹*p).im = 0 ∧ 0 ≤ (((t:ℂ)^4)⁻¹*p).re := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hp.1,
    mul_zero,zero_mul,add_zero,sub_zero,true_and]
  exact mul_nonneg (by positivity) hp.2

#print axioms positive_root
#print axioms scaled_nonneg
end Actual1655.EvenFlux
