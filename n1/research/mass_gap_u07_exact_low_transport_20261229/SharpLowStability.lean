import XuGap.SharpLowMinimax

/-!
# Comparison from a reference operator through the true nullspace

The bound tests the reference observation on the kernel of the
new observer, and the change of the Dirac operator on the new low
space. It requires no bound for a derivative of a spectral projection
or a generalized inverse, and it allows a change of rank.
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (D : E →ₗ[ℂ] E)
    (hd : ∀ i, adjoint D (D (b i)) = (e i : ℂ) • b i)
    {x : E} {h H a u : ℝ}

include hd in
theorem low_norm (hh : 0 ≤ h) (hx : Low b e (h^2) x) :
    ‖D x‖ ≤ h * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hh (norm_nonneg _))
  rw [kinetic_sum b e D hd,mul_pow,← parseval b x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : e i ≤ h^2
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp [hx i (lt_of_not_ge hi)]

include hd in
theorem leak (hH : 0 < H) (hu : 0 ≤ u) (hx : ‖D x‖ ≤ u * ‖x‖) :
    ‖hidden (project b e (H^2)) x‖ ≤ (u/H)*‖x‖ := by
  have h0 := (fine_floor b e D hd (H^2) x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [← eq_sub_of_add_eq' ((project_orthogonal b e (H^2)).norm_split x)] at h0
  rw [div_mul_eq_mul_div,le_div_iff₀ hH]
  apply le_of_sq_le_sq _ (mul_nonneg hu (norm_nonneg _))
  rw [mul_pow,mul_comm]
  exact h0

variable {P : E →ₗ[ℂ] E} (hp : Orthogonal P) {q : ℝ} {c : ℝ}

omit [FiniteDimensional ℂ E] in
include hp in
theorem on_buffer (hc : 0 ≤ c)
    (hd₁ : ∀ y, P y = 0 → ‖project b e q y‖ ≤ c * ‖y‖)
    (hx : ‖hidden (project b e q) x‖ ≤ a * ‖x‖) :
    ‖hidden P x‖ ≤ (c+a)*‖x‖ := by
  have hg : Angle b e q c P := by
    apply of_dual hp
    intro y hy
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd₁ y hy) 2
  have h₁ : ‖hidden P (project b e q x)‖ ≤ c * ‖x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
    rw [mul_pow]
    exact hg.projected x
  have h₂ := (hp.rest.contract (hidden (project b e q) x)).trans hx
  rw [add_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  have he := norm_add_le (hidden P (project b e q x)) (hidden P (hidden (project b e q) x))
  rw [← map_add,split] at he
  exact he

#print axioms XuGap.SharpLow.low_norm
#print axioms XuGap.SharpLow.leak
#print axioms XuGap.SharpLow.on_buffer

end XuGap.SharpLow
