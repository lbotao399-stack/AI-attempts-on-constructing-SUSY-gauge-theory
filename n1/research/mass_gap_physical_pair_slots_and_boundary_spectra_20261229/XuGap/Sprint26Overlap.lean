import XuGap.Sprint26PairedGap

/-!
# The original overlap and its full kernel

Here P is plus spin, F is the stationary occupied space. The operator
order is the one in gap_twisted_band_dec27, equation (2).
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {P H F : Submodule ℂ E} {c s : ℝ}

def overlap (P F : Submodule ℂ E) : E →ₗ[ℂ] E :=
  (pr P).comp (pr F) + (pr Pᗮ).comp (pr Fᗮ)

theorem overlap_apply (P F : Submodule ℂ E) (x : E) :
    overlap P F x = pr P (pr F x) + pr Pᗮ (pr Fᗮ x) := rfl

theorem pr_other (A : Submodule ℂ E) (x : E) : pr Aᗮ x = x - pr A x :=
  eq_sub_iff_add_eq'.mpr (pr_split A x)

theorem orthogonal_sum_sq (A : Submodule ℂ E) {x y : E} (hx : x ∈ A) (hy : y ∈ Aᗮ) :
    ‖x + y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [pr_sq A (x+y), map_add, map_add, pr_self hx, pr_zero.mpr hy, pr_self hy,
    pr_zero.mpr (A.le_orthogonal_orthogonal hx), zero_add, add_zero]

theorem overlap_norm (P F : Submodule ℂ E) (x : E) :
    ‖overlap P F x‖ = ‖pr F x - pr Pᗮ x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e : pr F x - pr Pᗮ x = pr P (pr F x) + -pr Pᗮ (pr Fᗮ x) := by
    rw [pr_other F, map_sub, ← sub_eq_add_neg, sub_sub_eq_add_sub,
      pr_split]
  rw [overlap_apply, e, orthogonal_sum_sq P (pr_mem _ _) (pr_mem _ _),
    orthogonal_sum_sq P (pr_mem _ _) (Pᗮ.neg_mem (pr_mem _ _)), norm_neg]

/-- Exact block identity, including singular values equal to one. -/
theorem overlap_energy (P F : Submodule ℂ E) (x : E) :
    ‖overlap P F x‖^2 = ‖pr F (pr P x)‖^2 + ‖pr Fᗮ (pr Pᗮ x)‖^2 := by
  have e : pr F x - pr Pᗮ x = pr F (pr P x) + -pr Fᗮ (pr Pᗮ x) := by
    rw [pr_other F, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← map_add, pr_split]
  rw [overlap_norm, e, orthogonal_sum_sq F (pr_mem _ _) (Fᗮ.neg_mem (pr_mem _ _)), norm_neg]

theorem overlap_plus {x : E} (hx : x ∈ P) (F : Submodule ℂ E) :
    ‖overlap P F x‖ = ‖pr F x‖ := by
  rw [overlap_norm, pr_zero.mpr (P.le_orthogonal_orthogonal hx), sub_zero]

theorem overlap_minus {x : E} (hx : x ∈ Pᗮ) (F : Submodule ℂ E) :
    ‖overlap P F x‖ = ‖pr Fᗮ x‖ := by
  rw [overlap_norm, pr_self hx, pr_other, norm_sub_rev]

/-- No index or spectral assumptions are needed for the full kernel. -/
theorem overlap_kernel (P F : Submodule ℂ E) :
    LinearMap.ker (overlap P F) = (Fᗮ ⊓ P) ⊔ (F ⊓ Pᗮ) := by
  apply le_antisymm
  · intro x hx
    have e := overlap_norm P F x
    rw [LinearMap.mem_ker.mp hx, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at e
    have q : pr Fᗮ x = pr P x := by
      rw [pr_other, e, pr_other, sub_sub_cancel]
    exact mem_sup.mpr ⟨pr P x, ⟨q ▸ pr_mem Fᗮ x, pr_mem _ _⟩,
      pr Pᗮ x, ⟨e ▸ pr_mem F x, pr_mem _ _⟩, pr_split P x⟩
  · apply sup_le
    · rintro x ⟨hf, hp⟩
      rw [LinearMap.mem_ker, ← norm_eq_zero, overlap_plus hp, pr_zero.mpr hf, norm_zero]
    · rintro x ⟨hf, hp⟩
      rw [LinearMap.mem_ker, ← norm_eq_zero, overlap_minus hp,
        pr_zero.mpr (F.le_orthogonal_orthogonal hf), norm_zero]

theorem overlap_gap (hc : 0 ≤ c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hm : ∀ w ∈ (F ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    ∀ x ∈ (LinearMap.ker (overlap P F))ᗮ, c * ‖x‖ ≤ ‖overlap P F x‖ := by
  rw [overlap_kernel, ← inf_orthogonal]
  rintro x ⟨hp, hn⟩
  have a := paired_reduced hc hs cs hm (pr P x)
    ⟨pr_preserves_orthogonal inf_le_right hp, pr_mem _ _⟩
  have b := hm (pr Pᗮ x) ⟨pr_preserves_orthogonal inf_le_right hn, pr_mem _ _⟩
  apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp
  rw [overlap_energy, mul_pow, pr_sq P x, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) a 2)
    (pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) b 2)

theorem overlap_full_gap (hc : 0 < c) (hc1 : c ≤ 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    LinearMap.ker (overlap P F) = Fᗮ ⊓ P ∧
    ∀ x ∈ (Fᗮ ⊓ P)ᗮ, c * ‖x‖ ≤ ‖overlap P F x‖ := by
  have k := overlap_kernel P F
  rw [full_minus hc hm, sup_bot_eq] at k
  refine ⟨k, ?_⟩
  rw [← k]
  have h : 0 ≤ 1 - c^2 := by nlinarith
  exact overlap_gap hc.le (Real.sqrt_nonneg (1 - c^2)) (by rw [Real.sq_sqrt h]; ring)
    (fun w hw => hm w hw.2)

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.overlap
#print axioms XuGap.Sprint26.overlap_apply
#print axioms XuGap.Sprint26.pr_other
#print axioms XuGap.Sprint26.orthogonal_sum_sq
#print axioms XuGap.Sprint26.overlap_norm
#print axioms XuGap.Sprint26.overlap_energy
#print axioms XuGap.Sprint26.overlap_plus
#print axioms XuGap.Sprint26.overlap_minus
#print axioms XuGap.Sprint26.overlap_kernel
#print axioms XuGap.Sprint26.overlap_gap
#print axioms XuGap.Sprint26.overlap_full_gap
