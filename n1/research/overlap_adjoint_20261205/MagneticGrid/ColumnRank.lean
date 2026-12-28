import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# The exact rank from two complementary tests

The lower bound only tests columns perpendicular to the two known
trial spaces. The upper bound tests the trial spaces themselves.
No eigenvalue continuity or index theorem enters the count.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem projection_contraction (F : Submodule ℂ E) (v : E) :
    ‖F.orthogonalProjection v‖ ≤ ‖v‖ := by
  nlinarith only [norm_sq_eq_add_norm_sq_projection v F,
    sq_nonneg ‖Fᗮ.orthogonalProjection v‖, norm_nonneg v]

theorem projection_inner (F : Submodule ℂ E) {x y : E} (hy : y ∈ F) :
    ‖⟪x,y⟫_ℂ‖ ≤ ‖F.orthogonalProjection x‖ * ‖y‖ := by
  have h := F.inner_orthogonalProjection_left_eq_right x y
  rw [orthogonalProjection_eq_self_iff.mpr hy] at h
  rw [← h]
  exact norm_inner_le_norm _ _

theorem annihilated_pair (F : Submodule ℂ E) (u v : E) (ortho : ⟪u,v⟫_ℂ = 0)
    {c ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1/2) (sep : 2*ε < c)
    (high : c * ‖u‖ ≤ ‖F.orthogonalProjection u‖)
    (low : ‖Fᗮ.orthogonalProjection v‖ ≤ ε * ‖v‖)
    (hz : F.orthogonalProjection (u+v) = 0) : u = 0 ∧ v = 0 := by
  have h := projection_inner Fᗮ (x := v) (orthogonalProjection_eq_zero_iff.mp hz)
  rw [inner_add_right, inner_eq_zero_symm.mp ortho, zero_add, inner_self_eq_norm_sq_to_K,
    norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
  have hv : ‖v‖ ≤ 2*ε*‖u‖ := by
    by_cases he : v = 0
    · rw [he,norm_zero]
      positivity
    have t := h.trans (mul_le_mul low (norm_add_le u v) (norm_nonneg _) (by positivity))
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
    nlinarith only [t, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]
  rw [map_add, add_eq_zero_iff_eq_neg] at hz
  rw [hz, norm_neg] at high
  have h' := (high.trans (projection_contraction F v)).trans hv
  have hu : u = 0 := by
    by_contra ne
    exact (not_lt_of_ge h') (mul_lt_mul_of_pos_right sep (norm_pos_iff.mpr ne))
  rw [hu, norm_zero, mul_zero] at hv
  exact ⟨hu, norm_le_zero_iff.mp hv⟩

theorem projected_rank_floor (F U V : Submodule ℂ E) (perp : V ≤ Uᗮ)
    {c ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1/2) (sep : 2*ε < c)
    (high : ∀ u ∈ U, c * ‖u‖ ≤ ‖F.orthogonalProjection u‖)
    (low : ∀ v ∈ V, ‖Fᗮ.orthogonalProjection v‖ ≤ ε * ‖v‖) :
    finrank ℂ U + finrank ℂ V ≤ finrank ℂ F := by
  let R : (U × V) →ₗ[ℂ] F := F.orthogonalProjection.toLinearMap.comp
    (U.subtype.coprod V.subtype)
  have hi : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ hz
    have ho := (U.mem_orthogonal _).mp (perp v.prop) u u.prop
    obtain ⟨p,q⟩ := annihilated_pair F u v ho hε hs sep (high u u.prop) (low v v.prop) hz
    exact Prod.ext (Subtype.ext p) (Subtype.ext q)
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective hi

/-- The reference projection has a deficit of four. -/
theorem six_two_rank (P F A B : Submodule ℂ E) (plus : A ≤ P) (minus : B ≤ Pᗮ)
    (six : finrank ℂ A = 6) (two : finrank ℂ B = 2)
    {c ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1/2) (sep : 2*ε < c)
    (hp : ∀ u ∈ Aᗮ ⊓ P, c * ‖u‖ ≤ ‖F.orthogonalProjection u‖)
    (hm : ∀ u ∈ Bᗮ ⊓ Pᗮ, c * ‖u‖ ≤ ‖Fᗮ.orthogonalProjection u‖)
    (lp : ∀ u ∈ A, ‖F.orthogonalProjection u‖ ≤ ε * ‖u‖)
    (lm : ∀ u ∈ B, ‖Fᗮ.orthogonalProjection u‖ ≤ ε * ‖u‖) :
    finrank ℂ F + 4 = finrank ℂ P := by
  have lp' : ∀ u ∈ A, ‖Fᗮᗮ.orthogonalProjection u‖ ≤ ε * ‖u‖ := by
    have aux (G : Submodule ℂ E) (e : G = F) :
        ∀ u ∈ A, ‖G.orthogonalProjection u‖ ≤ ε * ‖u‖ := by
      subst G
      exact lp
    exact aux _ F.orthogonal_orthogonal
  have h₁ := projected_rank_floor F (Aᗮ ⊓ P) B
    (minus.trans (orthogonal_le inf_le_right)) hε hs sep hp lm
  have h₂ := projected_rank_floor Fᗮ (Bᗮ ⊓ Pᗮ) A
    ((plus.trans P.le_orthogonal_orthogonal).trans (orthogonal_le inf_le_right)) hε hs sep hm lp'
  have p := finrank_add_inf_finrank_orthogonal plus
  have m := finrank_add_inf_finrank_orthogonal minus
  have r := F.finrank_add_finrank_orthogonal
  have t := P.finrank_add_finrank_orthogonal
  omega

theorem nearby_projection_le (F G : Submodule ℂ E)
    (near : ∀ x : E, x ≠ 0 →
      ‖(F.orthogonalProjection x:E) - (G.orthogonalProjection x:E)‖ < ‖x‖) :
    finrank ℂ F ≤ finrank ℂ G := by
  let S : F →ₗ[ℂ] G := G.orthogonalProjection.toLinearMap.comp F.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := S)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hz
  change G.orthogonalProjection u = 0 at hz
  apply Subtype.ext
  change (u:E) = 0
  by_contra ne
  have h := near u ne
  rw [orthogonalProjection_mem_subspace_eq_self, hz, Submodule.coe_zero, sub_zero] at h
  exact lt_irrefl _ h

theorem nearby_projection_rank (F G : Submodule ℂ E)
    (near : ∀ x : E, x ≠ 0 →
      ‖(F.orthogonalProjection x:E) - (G.orthogonalProjection x:E)‖ < ‖x‖) :
    finrank ℂ F = finrank ℂ G := by
  apply le_antisymm (nearby_projection_le F G near)
  apply nearby_projection_le
  intro x hx
  rw [norm_sub_rev]
  exact near x hx

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.projection_contraction
#print axioms XuGap.MagneticGrid.projection_inner
#print axioms XuGap.MagneticGrid.annihilated_pair
#print axioms XuGap.MagneticGrid.projected_rank_floor
#print axioms XuGap.MagneticGrid.six_two_rank
#print axioms XuGap.MagneticGrid.nearby_projection_le
#print axioms XuGap.MagneticGrid.nearby_projection_rank
