import XuGap.Sprint26EffectiveRead

/-!
# The two-column test for genuine trial data

Here B is the minus trial subspace. It need not equal the minus kernel
of any projection. The only occupied projection in this module is F.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {B P F : Submodule ℂ E} {c η : ℝ}

/-- An orthogonal splitting inside F, in the same counting norm. -/
theorem trial_split (B F : Submodule ℂ E) :
    B.map (pr F) ⊔ (F ⊓ Bᗮ) = F := by
  have h := sup_orthogonal_inf_of_completeSpace (read_le B F)
  rwa [read_missing, inf_comm Bᗮ F] at h

/-- The two inputs are first projected onto F, then onto the actual
receiver. Their missing space there is exactly the true plus kernel. -/
theorem trial_missing (B P F : Submodule ℂ E) :
    (response P F B (pr F))ᗮ ⊓ receiver P F B = Fᗮ ⊓ P := by
  rw [response, read_missing, receiver, ← inf_assoc, inf_orthogonal, trial_split]

theorem trial_rank_inside (lt : η < 1)
    (low : ∀ x ∈ B, ‖pr Fᗮ x‖ ≤ η * ‖x‖) :
    finrank ℂ B + finrank ℂ ↥(F ⊓ Bᗮ) = finrank ℂ F := by
  have z : B ⊓ Fᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hb, hf⟩
    have e := low x hb
    rw [pr_self hf] at e
    by_contra hn
    exact (not_lt_of_ge e) (by simpa using mul_lt_mul_of_pos_right lt (norm_pos_iff.mpr hn))
  have h := read_rank B F
  rw [z, finrank_bot, add_zero] at h
  have e := finrank_add_inf_finrank_orthogonal (read_le B F)
  rwa [read_missing, inf_comm Bᗮ F, h] at e

/-- The opposed high test is only on the complement of the trials.
Its constant transfers to the regular occupied part with no factor two. -/
theorem regular_floor (minus : B ≤ Pᗮ) (hc : 0 < c) (hc1 : c ≤ 1)
    (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    ∀ x ∈ F ⊓ Bᗮ, c * ‖x‖ ≤ ‖pr P x‖ := by
  have z : 0 ≤ 1-c^2 := by nlinarith
  have cs : c^2 + Real.sqrt (1-c^2)^2 = 1 := by rw [Real.sq_sqrt z]; ring
  have hs := Real.sqrt_nonneg (1-c^2)
  have a : ∀ w ∈ Bᗮ ⊓ Pᗮ, ‖pr F w‖ ≤ Real.sqrt (1-c^2) * ‖w‖ :=
    fun w hw => floor_to_ceiling F hs cs (high w hw) hc.le
  rintro x ⟨hf, hb⟩
  have e := reverse_ceiling hs a x hf
  have t : pr Pᗮ x ∈ Bᗮ ⊓ Pᗮ := ⟨pr_preserves_orthogonal minus hb, pr_mem _ _⟩
  rw [← pr_nested (show Bᗮ ⊓ Pᗮ ≤ Pᗮ from inf_le_right) x, pr_self t] at e
  simpa only [orthogonal_orthogonal] using ceiling_to_floor Pᗮ hc.le cs e

/-- Exact same-F criterion after a trial count has paid the index.
A two-dimensional minus trial gives a six-dimensional receiver. No
assumption that the unperturbed trials are exact zeros is present. -/
theorem trial_two_to_six (two : finrank ℂ B = 2)
    (index : finrank ℂ F + 4 = finrank ℂ P)
    (lt : η < 1) (low : ∀ x ∈ B, ‖pr Fᗮ x‖ ≤ η * ‖x‖)
    (hc : 0 < c) (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) :
    let r := finrank ℂ (response P F B (pr F))
    finrank ℂ (receiver P F B) = 6 ∧
    r + finrank ℂ ↥(Fᗮ ⊓ P) = 6 ∧ r + finrank ℂ ↥(F ⊓ Pᗮ) = 2 ∧
    (r = 2 ↔ F ⊓ Pᗮ = ⊥) ∧
    (r = 0 ↔ finrank ℂ ↥(F ⊓ Pᗮ) = 2) := by
  have eq := trial_rank_inside lt low
  have z : (F ⊓ Bᗮ) ⊓ Pᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨⟨hf, hb⟩, hp⟩
    have e := high x ⟨hb, hp⟩
    rw [pr_zero.mpr (F.le_orthogonal_orthogonal hf), norm_zero] at e
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right e hc)
  have u := signed_index P (F ⊓ Bᗮ)
  rw [z, finrank_bot] at u
  have v := signed_index P F
  have q := finrank_add_inf_finrank_orthogonal (response_le P F B (pr F))
  rw [trial_missing] at q
  dsimp only
  rw [← Submodule.finrank_eq_zero]
  have k : finrank ℂ (receiver P F B) = 6 := by unfold receiver; omega
  omega

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.trial_split
#print axioms XuGap.Sprint26.trial_missing
#print axioms XuGap.Sprint26.trial_rank_inside
#print axioms XuGap.Sprint26.regular_floor
#print axioms XuGap.Sprint26.trial_two_to_six
