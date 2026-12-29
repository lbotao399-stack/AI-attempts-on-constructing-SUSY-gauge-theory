import XuGap.Sprint26Overlap

/-!
# Residual and Gram bounds with the correct denominator

All estimates here are for the actual orthogonal projection onto the kernel,
before orthonormalizing a frame. They apply to arbitrary linear combinations.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {A B : Submodule ℂ E} {T : E →ₗ[ℂ] E} {c d : ℝ}

/-- A lower bound on the complement charges precisely the discarded part. -/
theorem kernel_residual
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖) (x : E) :
    c * ‖pr (LinearMap.ker T)ᗮ x‖ ≤ ‖T x‖ := by
  have h := gap _ (pr_mem _ x)
  have e := congrArg T (pr_split (LinearMap.ker T) x)
  rw [map_add, LinearMap.mem_ker.mp (pr_mem _ x), zero_add] at e
  rwa [e] at h

theorem projected_quadratic (hc : 0 ≤ c)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖) (x : E) :
    c^2 * ‖x‖^2 - ‖T x‖^2 ≤ c^2 * ‖pr (LinearMap.ker T) x‖^2 := by
  have h := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (kernel_residual gap x) 2
  rw [mul_pow] at h
  rw [pr_sq (LinearMap.ker T) x]
  linarith only [h]

theorem projected_defect (A : Submodule ℂ E) (x y : E) :
    ⟪x,y⟫_ℂ - ⟪pr A x,pr A y⟫_ℂ = ⟪pr Aᗮ x,pr Aᗮ y⟫_ℂ := by
  have p := pr_symm A x (pr A y)
  have q := pr_symm Aᗮ x (pr Aᗮ y)
  rw [pr_self (pr_mem _ _)] at p q
  rw [p, q, pr_other, inner_sub_right]

theorem projected_entry (hc : 0 ≤ c)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖) (x y : E) :
    c^2 * ‖⟪x,y⟫_ℂ - ⟪pr (LinearMap.ker T) x,pr (LinearMap.ker T) y⟫_ℂ‖ ≤
      ‖T x‖ * ‖T y‖ := by
  rw [projected_defect]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg c)).trans ?_
  rw [sq, mul_mul_mul_comm]
  exact mul_le_mul (kernel_residual gap x) (kernel_residual gap y)
    (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)

def amplitude (c d : ℝ) : ℝ := Real.sqrt (1 - (d/c)^2)

theorem amplitude_data (hd : 0 ≤ d) (h : d < c) :
    0 < amplitude c d ∧ (amplitude c d)^2 + (d/c)^2 = 1 := by
  have hc := hd.trans_lt h
  have e : d/c < 1 := (div_lt_one hc).mpr h
  have t : 0 < 1 - (d/c)^2 := by nlinarith [div_nonneg hd hc.le]
  unfold amplitude
  exact ⟨Real.sqrt_pos.mpr t, by rw [Real.sq_sqrt t.le]; ring⟩

theorem projected_floor (hd : 0 ≤ d) (lt : d < c)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖)
    {x : E} (res : ‖T x‖ ≤ d * ‖x‖) :
    amplitude c d * ‖x‖ ≤ ‖pr (LinearMap.ker T) x‖ := by
  have e : ‖pr (LinearMap.ker T)ᗮ x‖ ≤ d/c * ‖x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hd.trans_lt lt), mul_comm]
    exact (kernel_residual gap x).trans res
  obtain ⟨a, b⟩ := amplitude_data hd lt
  simpa only [orthogonal_orthogonal] using ceiling_to_floor (LinearMap.ker T)ᗮ a.le b e

/-- A lower bound from A to B pays the inverse bound only on the surviving
part of B. The discarded dimension is exact. -/
theorem reverse_with_loss (hc : 0 < c)
    (h : ∀ x ∈ A, c * ‖x‖ ≤ ‖pr B x‖) :
    finrank ℂ A + finrank ℂ ↥(Aᗮ ⊓ B) = finrank ℂ B ∧
    (∀ y ∈ (Aᗮ ⊓ B)ᗮ ⊓ B, c * ‖y‖ ≤ ‖pr A y‖) ∧
    (∀ y ∈ B, pr A y = 0 ↔ y ∈ Aᗮ ⊓ B) := by
  have e := signed_index B A
  rw [read_injective hc h, finrank_bot, zero_add] at e
  refine ⟨by omega, ?_, ?_⟩
  · rw [← read_range]
    exact reverse_on_image h
  · intro y hy
    simp only [pr_zero, mem_inf, hy, and_true]

theorem floor_gram (hc : 0 ≤ c) {x : E} (hx : c * ‖x‖ ≤ ‖pr B x‖) :
    c^2 * ‖x‖^2 ≤ ‖pr B x‖^2 ∧ ‖pr B x‖^2 ≤ ‖x‖^2 := by
  constructor
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) hx 2
  · linarith only [pr_sq B x, sq_nonneg ‖pr Bᗮ x‖]

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.kernel_residual
#print axioms XuGap.Sprint26.projected_quadratic
#print axioms XuGap.Sprint26.projected_defect
#print axioms XuGap.Sprint26.projected_entry
#print axioms XuGap.Sprint26.amplitude
#print axioms XuGap.Sprint26.amplitude_data
#print axioms XuGap.Sprint26.projected_floor
#print axioms XuGap.Sprint26.reverse_with_loss
#print axioms XuGap.Sprint26.floor_gram
