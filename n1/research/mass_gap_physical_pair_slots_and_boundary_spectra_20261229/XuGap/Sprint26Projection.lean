import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal readings with their actual missing columns

All subspaces use the same complex counting Hilbert space. A projection is
viewed as an endomorphism so that the input and output norms live in E.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Orthogonal projection with its output included into the original space. -/
def pr (A : Submodule ℂ E) : E →ₗ[ℂ] E :=
  A.subtype.comp A.orthogonalProjection.toLinearMap

theorem pr_mem (A : Submodule ℂ E) (x : E) : pr A x ∈ A :=
  (A.orthogonalProjection x).property

theorem pr_self {A : Submodule ℂ E} {x : E} (hx : x ∈ A) : pr A x = x :=
  orthogonalProjection_eq_self_iff.mpr hx

theorem pr_zero {A : Submodule ℂ E} {x : E} : pr A x = 0 ↔ x ∈ Aᗮ := by
  change (A.orthogonalProjection x : E) = ((0 : A) : E) ↔ _
  rw [Subtype.coe_inj, orthogonalProjection_eq_zero_iff]

theorem pr_split (A : Submodule ℂ E) (x : E) : pr A x + pr Aᗮ x = x :=
  A.orthogonalProjection_add_orthogonalProjection_orthogonal x

theorem pr_sq (A : Submodule ℂ E) (x : E) :
    ‖x‖ ^ 2 = ‖pr A x‖ ^ 2 + ‖pr Aᗮ x‖ ^ 2 :=
  norm_sq_eq_add_norm_sq_projection x A

theorem pr_symm (A : Submodule ℂ E) (x y : E) :
    ⟪pr A x, y⟫_ℂ = ⟪x, pr A y⟫_ℂ :=
  A.inner_orthogonalProjection_left_eq_right x y

theorem pr_inner (A : Submodule ℂ E) (x : E) :
    ‖⟪pr A x, x⟫_ℂ‖ = ‖pr A x‖ ^ 2 := by
  have h := pr_symm A (pr A x) x
  rw [pr_self (pr_mem A x)] at h
  rw [h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

/-- The exact codimension formula includes any missing opposite columns. -/
theorem signed_index (P F : Submodule ℂ E) :
    finrank ℂ ↥(Fᗮ ⊓ P) + finrank ℂ F =
    finrank ℂ ↥(F ⊓ Pᗮ) + finrank ℂ P := by
  have e := finrank_sup_add_finrank_inf_eq F Pᗮ
  have f := finrank_add_finrank_orthogonal (F ⊔ Pᗮ)
  rw [← inf_orthogonal, orthogonal_orthogonal] at f
  have g := finrank_add_finrank_orthogonal P
  omega

/-- The missing part in B is exactly the orthogonal complement of A inside B. -/
theorem read_missing (A B : Submodule ℂ E) :
    (A.map (pr B))ᗮ ⊓ B = Aᗮ ⊓ B := by
  ext y
  simp only [mem_inf, mem_orthogonal]
  constructor
  · rintro ⟨h, hy⟩
    refine ⟨fun x hx => ?_, hy⟩
    have e := h (pr B x) ⟨x, hx, rfl⟩
    rwa [pr_symm, pr_self hy] at e
  · rintro ⟨h, hy⟩
    refine ⟨?_, hy⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [pr_symm, pr_self hy]
    exact h x hx

theorem read_le (A B : Submodule ℂ E) : A.map (pr B) ≤ B := by
  rintro _ ⟨x, _, rfl⟩
  exact pr_mem B x

theorem read_range (A B : Submodule ℂ E) :
    A.map (pr B) = (Aᗮ ⊓ B)ᗮ ⊓ B := by
  have h := finrank_add_inf_finrank_orthogonal (read_le A B)
  rw [read_missing] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← read_missing A B]
    exact le_inf ((A.map (pr B)).le_orthogonal_orthogonal.trans
      (orthogonal_le inf_le_left)) (read_le A B)
  · have t := finrank_add_inf_finrank_orthogonal (show Aᗮ ⊓ B ≤ B from inf_le_right)
    omega

theorem read_rank (A B : Submodule ℂ E) :
    finrank ℂ (A.map (pr B)) + finrank ℂ ↥(A ⊓ Bᗮ) = finrank ℂ A := by
  have h := finrank_add_inf_finrank_orthogonal (read_le A B)
  rw [read_missing] at h
  have t := signed_index B A
  omega

theorem read_injective {A B : Submodule ℂ E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ A, c * ‖x‖ ≤ ‖pr B x‖) : A ⊓ Bᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hy⟩
  have e := h x hx
  rw [pr_zero.mpr hy, norm_zero] at e
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right e hc)

/-- Reversal on the image loses no constant, even for a rectangular reading. -/
theorem reverse_on_image {A B : Submodule ℂ E} {c : ℝ}
    (h : ∀ x ∈ A, c * ‖x‖ ≤ ‖pr B x‖) :
    ∀ y ∈ A.map (pr B), c * ‖y‖ ≤ ‖pr A y‖ := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hz : x = 0
  · simp [hz]
  have e : ‖⟪pr A (pr B x), x⟫_ℂ‖ ≤ ‖pr A (pr B x)‖ * ‖x‖ := norm_inner_le_norm _ _
  rw [pr_symm, pr_self hx, pr_inner] at e
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith only [e, mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg (pr B x))]

theorem read_onto {A B : Submodule ℂ E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ A, c * ‖x‖ ≤ ‖pr B x‖)
    (dim : finrank ℂ B ≤ finrank ℂ A) : A.map (pr B) = B := by
  have t := read_rank A B
  rw [read_injective hc h, finrank_bot, add_zero] at t
  exact Submodule.eq_of_le_of_finrank_eq (read_le A B)
    (le_antisymm (Submodule.finrank_mono (read_le A B)) (dim.trans t.ge))

theorem reverse_floor {A B : Submodule ℂ E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ A, c * ‖x‖ ≤ ‖pr B x‖)
    (dim : finrank ℂ B ≤ finrank ℂ A) :
    ∀ y ∈ B, c * ‖y‖ ≤ ‖pr A y‖ := by
  have e := reverse_on_image h
  rwa [read_onto hc h dim] at e

/-- Duality for the upper bound, with arbitrary source and target dimensions. -/
theorem reverse_ceiling {A B : Submodule ℂ E} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ A, ‖pr B x‖ ≤ s * ‖x‖) :
    ∀ y ∈ B, ‖pr A y‖ ≤ s * ‖y‖ := by
  intro y hy
  by_cases hz : pr A y = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hs (norm_nonneg _)
  have e : ‖⟪pr B (pr A y), y⟫_ℂ‖ ≤ ‖pr B (pr A y)‖ * ‖y‖ := norm_inner_le_norm _ _
  rw [pr_symm, pr_self hy, pr_inner] at e
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith only [e, mul_le_mul_of_nonneg_right (h _ (pr_mem A y)) (norm_nonneg y)]

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.pr
#print axioms XuGap.Sprint26.pr_mem
#print axioms XuGap.Sprint26.pr_self
#print axioms XuGap.Sprint26.pr_zero
#print axioms XuGap.Sprint26.pr_split
#print axioms XuGap.Sprint26.pr_sq
#print axioms XuGap.Sprint26.pr_symm
#print axioms XuGap.Sprint26.pr_inner
#print axioms XuGap.Sprint26.signed_index
#print axioms XuGap.Sprint26.read_missing
#print axioms XuGap.Sprint26.read_le
#print axioms XuGap.Sprint26.read_range
#print axioms XuGap.Sprint26.read_rank
#print axioms XuGap.Sprint26.read_injective
#print axioms XuGap.Sprint26.reverse_on_image
#print axioms XuGap.Sprint26.read_onto
#print axioms XuGap.Sprint26.reverse_floor
#print axioms XuGap.Sprint26.reverse_ceiling
