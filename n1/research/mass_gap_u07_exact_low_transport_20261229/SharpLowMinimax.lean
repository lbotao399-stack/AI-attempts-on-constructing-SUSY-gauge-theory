import XuGap.SharpLowResidual

/-!
# The exact converse allows arbitrary reconstruction algorithms

For a bound relative to the high component, testing any decoder at
zero output is necessary. The sharp linear map already attains the
resulting bound on all inputs. No continuity or linearity is imposed
in the necessity direction.
-/

noncomputable section
open LinearMap XuGap.Sprint07
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] {P : E →ₗ[ℂ] E} {b : OrthonormalBasis ι ℂ E}
    {e : ι → ℝ} {q c : ℝ} (hp : Orthogonal P)

include hp in
theorem of_dual (h : ∀ x, P x = 0 → ‖project b e q x‖^2 ≤ c^2 * ‖x‖^2) :
    Angle b e q c P := by
  intro x hx
  let w := hidden P x
  have he : ⟪project b e q w, x⟫_ℂ = (‖w‖^2 : ℝ) := by
    rw [(project_orthogonal b e q).symm,(project_fix x).mpr hx]
    exact hp.rest.energy x
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (project b e q w) x
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (h w (hp.kill x)) (sq_nonneg ‖x‖))
  change ‖w‖^2 ≤ _
  by_cases hw : w = 0
  · rw [hw,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hw))
    rw [sq (‖w‖^2),mul_comm (c^2),mul_assoc] at h3
    exact h3

variable [FiniteDimensional ℂ E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (B : E →ₗ[ℂ] Y) (hc : 0 < c) (hc' : c < 1)

include hc hc' in
theorem minimax :
    Angle b e q c (retainedSpace B) ↔
      ∃ D : Y → E, ∀ x, (1-c^2)*‖x-D (normalized B x)‖^2 ≤ ‖hidden (project b e q) x‖^2 := by
  constructor
  · intro h
    refine ⟨fromOutput hc hc' B (project b e q),fun x => ?_⟩
    have he : fromOutput hc hc' B (project b e q) (normalized B x) =
        recover hc hc' (retainedSpace B) (project b e q) x :=
      same_input hc hc' _ (retained_orthogonal B) x
    rw [he]
    exact (h.residual hc hc' (retained_orthogonal B) x).trans_eq
      (sub_eq_of_eq_add' ((project_orthogonal b e q).norm_split x).symm)
  · rintro ⟨D,h⟩
    have hz := h 0
    rw [map_zero,zero_sub,norm_neg,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hz
    have h0 : D 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hz (show 0 < 1-c^2 by nlinarith)) (sq_nonneg _)))
    apply of_dual (retained_orthogonal B)
    intro x hx
    have he := h x
    rw [((normalized_polar B).kernel x).mp hx,h0,sub_zero] at he
    linarith only [he,(project_orthogonal b e q).norm_split x]

#print axioms XuGap.SharpLow.of_dual
#print axioms XuGap.SharpLow.minimax

end XuGap.SharpLow
