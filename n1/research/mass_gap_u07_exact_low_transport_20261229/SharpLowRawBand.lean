import XuGap.SharpLowRawIterate
import XuGap.SharpLowProject

/-!
# The loss against a polynomial approximation of the low filter

Only pass band and stop band bounds are needed. The transition
band is unrestricted within the global contraction estimate.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y]

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
theorem energy_diff {x y : E} {r d : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hd : ‖x-y‖ ≤ d*r) : ‖x‖^2 - ‖y‖^2 ≤ 2*d*r^2 := by
  have ht := (norm_sub_norm_le x y).trans hd
  have hu : ‖x‖ + ‖y‖ ≤ 2*r := by linarith
  have hv := mul_le_mul ht hu (by positivity) ((norm_nonneg _).trans hd)
  linarith only [hv]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y] in
theorem deficit_compare {A : E →ₗ[ℂ] Y} (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
    {x y : E} {r d : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hd : ‖x-y‖ ≤ d*r) :
    ‖x‖^2 - ‖A x‖^2 ≤ ‖y‖^2 - ‖A y‖^2 + 4*d*r^2 := by
  have he : ‖A y - A x‖ ≤ d*r := by
    rw [← map_sub]
    exact (ha _).trans ((norm_sub_rev _ _).le.trans hd)
  have hv := energy_diff ((ha _).trans hy) ((ha _).trans hx) he
  linarith only [hv,energy_diff hx hy hd]

variable {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ E}
    {e : ι → ℝ} {q c d r : ℝ} {A : E →ₗ[ℂ] Y} {F : E →ₗ[ℂ] E}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y] in
theorem stop_band (ha : ∀ x, ‖A x‖ ≤ ‖x‖) (hf : ∀ x, ‖F x‖ ≤ ‖x‖)
    (hl : ∀ x, Low b e q x → ‖x‖^2 - ‖A x‖^2 ≤ c^2 * ‖x‖^2)
    (hs : ∀ x, ‖hidden (project b e q) (F x)‖ ≤ d * ‖x‖)
    (hr : c^2 + 4*d ≤ r^2) : Budget A F r := by
  intro x
  let y := project b e q (F x)
  have hy : ‖y‖ ≤ ‖x‖ := ((project_orthogonal b e q).contract _).trans (hf x)
  have hc := (hl y (project_low b e q (F x))).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _))
  refine (deficit_compare ha (hf x) hy (hs x)).trans ?_
  linarith only [hc,mul_le_mul_of_nonneg_right hr (sq_nonneg ‖x‖)]

#print axioms XuGap.SharpLow.energy_diff
#print axioms XuGap.SharpLow.deficit_compare
#print axioms XuGap.SharpLow.stop_band

end XuGap.SharpLow
