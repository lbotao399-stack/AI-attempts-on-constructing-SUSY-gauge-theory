import XuGap.SharpLowWindow

/-!
# The closed low projection and its dual angle estimate

The buffered recovery uses this projector for certification only.
The exact recovery uses it in the operator itself, including the
entire eigenspace when a physical level hits the threshold.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (q : ℝ)

theorem multiplier_symm (f : ℝ → ℝ) : (multiplier b e f).IsSymmetric := by
  intro x y
  rw [← b.sum_inner_mul_inner,← b.sum_inner_mul_inner x]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm (multiplier b e f x) (b i),
    ← inner_conj_symm x (b i)]
  simp only [← b.repr_apply_apply,coordinate]
  simp only [map_mul,Complex.conj_ofReal,mul_left_comm,mul_assoc]

def project := multiplier b e (fun t => if t ≤ q then 1 else 0)

theorem project_coord (x : E) (i : ι) : b.repr (project b e q x) i =
    if e i ≤ q then b.repr x i else 0 := by
  rw [project,coordinate]
  split <;> simp

theorem project_low (x : E) : Low b e q (project b e q x) := by
  intro i hi
  rw [project_coord,if_neg (not_le.mpr hi)]

theorem project_orthogonal : Orthogonal (project b e q) := by
  refine ⟨?_,multiplier_symm b e _⟩
  intro x
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [project_coord,project_coord]
  split <;> rfl

variable {P : E →ₗ[ℂ] E} {c : ℝ} {b e q}

theorem Angle.dual (h : Angle b e q c P) (hp : Orthogonal P)
    {x : E} (hx : P x = 0) : ‖project b e q x‖^2 ≤ c^2 * ‖x‖^2 := by
  let w := project b e q x
  have he : ⟪hidden P w, x⟫_ℂ = (‖w‖^2 : ℝ) := by
    rw [hp.rest.symm,hidden_apply P x,hx,sub_zero]
    exact (project_orthogonal b e q).energy x
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (hidden P w) x
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (h w (project_low b e q x))
    (sq_nonneg ‖x‖))
  by_cases hw : w = 0
  · change ‖w‖^2 ≤ _
    rw [hw,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hw))
    rw [sq (‖w‖^2),mul_comm (c^2),mul_assoc] at h3
    exact h3

#print axioms XuGap.SharpLow.multiplier_symm
#print axioms XuGap.SharpLow.project
#print axioms XuGap.SharpLow.project_coord
#print axioms XuGap.SharpLow.project_low
#print axioms XuGap.SharpLow.project_orthogonal
#print axioms XuGap.SharpLow.Angle.dual

end XuGap.SharpLow
