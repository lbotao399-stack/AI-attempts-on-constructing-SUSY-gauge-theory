import XuGap.Sprint26GraphAngle
import XuGap.Sprint26ResidualGram

/-!
# Chiral rank loss and the subthreshold Gram

A six/two trial count is not a six/two exact kernel. The two actual null
spaces are used below. The threshold uses the old reduced floor throughout.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {A B P H F : Submodule ℂ E} {c s d : ℝ}

/-- The part of the old space killed by projection onto the new space. -/
def lost (old new : Submodule ℂ E) : Submodule ℂ E := newᗮ ⊓ old

theorem lost_iff {x : E} (hx : x ∈ A) : x ∈ lost A B ↔ pr B x = 0 := by
  simp only [lost, mem_inf, pr_zero, hx, and_true]

/-- Only a residual on the actual new columns is required. -/
theorem sector_floor (hd : 0 ≤ d) (lt : d < c)
    (gap : ∀ z ∈ (Hᗮ ⊓ P)ᗮ ⊓ P, c * ‖z‖ ≤ ‖pr H z‖)
    {x : E} (hx : x ∈ P) (res : ‖pr H x‖ ≤ d * ‖x‖) :
    amplitude c d * ‖x‖ ≤ ‖pr (Hᗮ ⊓ P) x‖ := by
  let K := Hᗮ ⊓ P
  have e := gap (pr Kᗮ x) ⟨pr_mem _ _, pr_rest (show K ≤ P from inf_le_right) hx⟩
  have q := congrArg (pr H) (pr_split K x)
  rw [map_add, pr_zero.mpr (show pr K x ∈ Hᗮ from (pr_mem K x).1), zero_add] at q
  rw [q] at e
  have h : ‖pr Kᗮ x‖ ≤ d/c * ‖x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hd.trans_lt lt), mul_comm]
    exact e.trans res
  obtain ⟨a, b⟩ := amplitude_data hd lt
  simpa only [orthogonal_orthogonal] using ceiling_to_floor Kᗮ a.le b h

/-- The old plus floor and the old minus floor are both reduced. -/
theorem transition_floors (hd : 0 ≤ d) (lt : d < c)
    (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (gap : ∀ z ∈ (H ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖z‖ ≤ ‖pr Hᗮ z‖)
    (dif : ∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖) :
    (∀ x ∈ Fᗮ ⊓ P, amplitude c d * ‖x‖ ≤ ‖pr (Hᗮ ⊓ P) x‖) ∧
    (∀ x ∈ F ⊓ Pᗮ, amplitude c d * ‖x‖ ≤ ‖pr (H ⊓ Pᗮ) x‖) := by
  obtain ⟨a, _⟩ := (chord_iff hd).mp dif
  constructor
  · rintro x ⟨hf, hp⟩
    have h := dif x
    rw [pr_zero.mpr hf, zero_sub, norm_neg] at h
    exact sector_floor hd lt (paired_reduced (hd.trans_lt lt).le hs cs gap) hp h
  · rintro x ⟨hf, hp⟩
    have g : ∀ z ∈ (Hᗮᗮ ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖z‖ ≤ ‖pr Hᗮ z‖ := by
      simpa only [orthogonal_orthogonal] using gap
    simpa only [orthogonal_orthogonal] using sector_floor hd lt g hp (a x hf)

/-- At fixed occupied rank, losses in the two chiral readings match.
No counterterm from a change of index is silently discarded. -/
theorem transition_loss (hd : 0 ≤ d) (lt : d < c)
    (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (gap : ∀ z ∈ (H ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖z‖ ≤ ‖pr Hᗮ z‖)
    (dif : ∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖)
    (rank : finrank ℂ F = finrank ℂ H) :
    finrank ℂ ↥(Fᗮ ⊓ P) + finrank ℂ (lost (Hᗮ ⊓ P) (Fᗮ ⊓ P)) = finrank ℂ ↥(Hᗮ ⊓ P) ∧
    finrank ℂ ↥(F ⊓ Pᗮ) + finrank ℂ (lost (H ⊓ Pᗮ) (F ⊓ Pᗮ)) = finrank ℂ ↥(H ⊓ Pᗮ) ∧
    finrank ℂ (lost (Hᗮ ⊓ P) (Fᗮ ⊓ P)) = finrank ℂ (lost (H ⊓ Pᗮ) (F ⊓ Pᗮ)) ∧
    (∀ x ∈ (lost (Hᗮ ⊓ P) (Fᗮ ⊓ P))ᗮ ⊓ (Hᗮ ⊓ P),
      amplitude c d * ‖x‖ ≤ ‖pr (Fᗮ ⊓ P) x‖) ∧
    (∀ x ∈ (lost (H ⊓ Pᗮ) (F ⊓ Pᗮ))ᗮ ⊓ (H ⊓ Pᗮ),
      amplitude c d * ‖x‖ ≤ ‖pr (F ⊓ Pᗮ) x‖) := by
  have pos := (amplitude_data hd lt).1
  obtain ⟨a, b⟩ := transition_floors hd lt hs cs gap dif
  obtain ⟨m, u, _⟩ := reverse_with_loss pos a
  obtain ⟨n, v, _⟩ := reverse_with_loss pos b
  refine ⟨m, n, ?_, u, v⟩
  unfold lost
  have e := signed_index P H
  have f := signed_index P F
  omega

/-- Exact six/two dichotomy with a possible intermediate complex rank.
Evenness would require additional reality data. -/
theorem six_two_loss (hd : 0 ≤ d) (lt : d < c)
    (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (gap : ∀ z ∈ (H ⊓ Pᗮ)ᗮ ⊓ Pᗮ, c * ‖z‖ ≤ ‖pr Hᗮ z‖)
    (dif : ∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖)
    (rank : finrank ℂ F = finrank ℂ H)
    (six : finrank ℂ ↥(Hᗮ ⊓ P) = 6) (two : finrank ℂ ↥(H ⊓ Pᗮ) = 2) :
    let r := finrank ℂ (lost (Hᗮ ⊓ P) (Fᗮ ⊓ P))
    r ≤ 2 ∧ finrank ℂ ↥(Fᗮ ⊓ P) + r = 6 ∧ finrank ℂ ↥(F ⊓ Pᗮ) + r = 2 ∧
    (r = 2 ↔ F ⊓ Pᗮ = ⊥) ∧ (r = 0 ↔ finrank ℂ ↥(F ⊓ Pᗮ) = 2) := by
  obtain ⟨m, n, e, _⟩ := transition_loss hd lt hs cs gap dif rank
  dsimp only
  rw [← Submodule.finrank_eq_zero]
  omega

/-- In a four/zero sector, full-kernel equality of dimensions suffices.
The residual need only be tested on the new kernel. This version also works
without a global projection chord estimate. -/
theorem full_kernel_gram {T W : E →ₗ[ℂ] E} (hd : 0 ≤ d) (lt : d < c)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖)
    (res : ∀ x ∈ LinearMap.ker W, ‖T x‖ ≤ d * ‖x‖)
    (dim : finrank ℂ (LinearMap.ker T) ≤ finrank ℂ (LinearMap.ker W)) :
    (LinearMap.ker T).map (pr (LinearMap.ker W)) = LinearMap.ker W ∧
    (∀ x ∈ LinearMap.ker T, (1 - (d/c)^2) * ‖x‖^2 ≤ ‖pr (LinearMap.ker W) x‖^2 ∧
      ‖pr (LinearMap.ker W) x‖^2 ≤ ‖x‖^2) := by
  have a := fun x hx => projected_floor hd lt gap (res x hx)
  obtain ⟨hp, he⟩ := amplitude_data hd lt
  have b := reverse_floor hp a dim
  have rank := (reverse_with_loss hp a).1
  refine ⟨read_onto hp b (by omega), fun x hx => ?_⟩
  rw [show 1 - (d/c)^2 = amplitude c d ^ 2 by linarith only [he]]
  exact floor_gram hp.le (b x hx)

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.lost
#print axioms XuGap.Sprint26.lost_iff
#print axioms XuGap.Sprint26.sector_floor
#print axioms XuGap.Sprint26.transition_floors
#print axioms XuGap.Sprint26.transition_loss
#print axioms XuGap.Sprint26.six_two_loss
#print axioms XuGap.Sprint26.full_kernel_gram
