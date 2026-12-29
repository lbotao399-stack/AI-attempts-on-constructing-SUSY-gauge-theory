import XuGap.Sprint26Projection

/-!
# Paired gap without a factor two

The opposite-spin test may omit the actual minus kernel. This is important
when that kernel has positive dimension. No singular basis is chosen.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {P H F A B : Submodule ℂ E} {c s : ℝ}

theorem pr_nested (h : A ≤ B) (x : E) : pr A (pr B x) = pr A x :=
  congrArg (fun z : A => (z : E)) (orthogonalProjection_orthogonalProjection_of_le h x)

theorem pr_rest (h : A ≤ B) {x : E} (hx : x ∈ B) : pr Aᗮ x ∈ B := by
  have e := pr_split A x
  rw [show pr Aᗮ x = x - pr A x from eq_sub_iff_add_eq'.mpr e]
  exact B.sub_mem hx (h (pr_mem A x))

theorem pr_preserves_orthogonal (h : A ≤ B) {x : E} (hx : x ∈ Aᗮ) :
    pr B x ∈ Aᗮ := by
  rw [← pr_zero, pr_nested h, pr_zero]
  exact hx

theorem floor_to_ceiling (B : Submodule ℂ E) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    {x : E} (low : c * ‖x‖ ≤ ‖pr Bᗮ x‖) (hc : 0 ≤ c) :
    ‖pr B x‖ ≤ s * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))).mp
  have e := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) low 2
  rw [mul_pow] at e ⊢
  linarith only [e, pr_sq B x, congrArg (fun r : ℝ => r * ‖x‖^2) cs]

theorem ceiling_to_floor (B : Submodule ℂ E) (hc : 0 ≤ c) (cs : c^2 + s^2 = 1)
    {x : E} (high : ‖pr B x‖ ≤ s * ‖x‖) :
    c * ‖x‖ ≤ ‖pr Bᗮ x‖ := by
  apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp
  have e := pow_le_pow_left₀ (norm_nonneg _) high 2
  rw [mul_pow] at e ⊢
  linarith only [e, pr_sq B x, congrArg (fun r : ℝ => r * ‖x‖^2) cs]

/-- The exact lower bound for the occupied-to-plus reading after removing
the actual minus kernel. -/
theorem occupied_reduced (hc : 0 ≤ c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hm : ∀ w ∈ (F ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    ∀ v ∈ (F ⊓ Pᗮ)ᗮ ⊓ F, c * ‖v‖ ≤ ‖pr P v‖ := by
  have h : ∀ w ∈ (F ⊓ Pᗮ)ᗮ ⊓ Pᗮ, ‖pr F w‖ ≤ s * ‖w‖ :=
    fun w hw => floor_to_ceiling F hs cs (hm w hw) hc
  rintro v ⟨hv, hf⟩
  have e := reverse_ceiling hs h v hf
  have t : pr Pᗮ v ∈ (F ⊓ Pᗮ)ᗮ ⊓ Pᗮ :=
    ⟨pr_preserves_orthogonal inf_le_right hv, pr_mem _ _⟩
  rw [← pr_nested (show (F ⊓ Pᗮ)ᗮ ⊓ Pᗮ ≤ Pᗮ from inf_le_right) v, pr_self t] at e
  have a := ceiling_to_floor Pᗮ hc cs e
  simpa only [orthogonal_orthogonal] using a

theorem drop_minus (P F : Submodule ℂ E) :
    ((F ⊓ Pᗮ)ᗮ ⊓ F).map (pr P) = F.map (pr P) := by
  apply le_antisymm (map_mono inf_le_right)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨pr (F ⊓ Pᗮ)ᗮ x, ⟨pr_mem _ _, pr_rest inf_le_left hx⟩, ?_⟩
  have e := congrArg (pr P) (pr_split (F ⊓ Pᗮ) x)
  rw [map_add, pr_zero.mpr (pr_mem (F ⊓ Pᗮ) x).2, zero_add] at e
  exact e

/-- The very same constant controls every nonzero plus direction. -/
theorem paired_reduced (hc : 0 ≤ c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hm : ∀ w ∈ (F ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    ∀ u ∈ (Fᗮ ⊓ P)ᗮ ⊓ P, c * ‖u‖ ≤ ‖pr F u‖ := by
  have h := reverse_on_image (occupied_reduced hc hs cs hm)
  rw [drop_minus, read_range] at h
  rintro u ⟨hu, hp⟩
  have a := h u ⟨hu, hp⟩
  have b : u ∈ (F ⊓ Pᗮ)ᗮ := orthogonal_le (show F ⊓ Pᗮ ≤ Pᗮ from inf_le_right)
    (P.le_orthogonal_orthogonal hp)
  have t : pr F u ∈ (F ⊓ Pᗮ)ᗮ ⊓ F :=
    ⟨pr_preserves_orthogonal inf_le_left b, pr_mem _ _⟩
  rwa [← pr_nested (show (F ⊓ Pᗮ)ᗮ ⊓ F ≤ F from inf_le_right) u, pr_self t] at a

theorem full_minus (hc : 0 < c) (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    F ⊓ Pᗮ = ⊥ := by
  have h := read_injective hc hm
  simpa only [orthogonal_orthogonal, inf_comm] using h

/-- The full minus bound needs no prior index assumption. -/
theorem paired_plus (hc : 0 < c) (hc1 : c ≤ 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    ∀ u ∈ (Fᗮ ⊓ P)ᗮ ⊓ P, c * ‖u‖ ≤ ‖pr F u‖ := by
  have h : 0 ≤ 1 - c^2 := by nlinarith
  exact paired_reduced hc.le (Real.sqrt_nonneg (1 - c^2))
    (by rw [Real.sq_sqrt h]; ring) (fun w hw => hm w hw.2)

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.pr_nested
#print axioms XuGap.Sprint26.pr_rest
#print axioms XuGap.Sprint26.pr_preserves_orthogonal
#print axioms XuGap.Sprint26.floor_to_ceiling
#print axioms XuGap.Sprint26.ceiling_to_floor
#print axioms XuGap.Sprint26.occupied_reduced
#print axioms XuGap.Sprint26.drop_minus
#print axioms XuGap.Sprint26.paired_reduced
#print axioms XuGap.Sprint26.full_minus
#print axioms XuGap.Sprint26.paired_plus
