import XuGap.Sprint26Overlap
import Mathlib.Tactic.FieldSimp

/-!
# Exact angle of the stationary graph

The angular budget is an ordinary operator norm on the same Hilbert space.
This file does not assert any weighted row or column bound.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {H F P : Submodule ℂ E} {C : E →ₗ[ℂ] E} {b d t c s : ℝ}

/-- The projection is determined by the very same H+C as in Band.band_graph. -/
def graph (H : Submodule ℂ E) (C : E →ₗ[ℂ] E) : Submodule ℂ E :=
  LinearMap.range (pr H + C)

/-- The Stationary (1) displacement with the input and output projected. -/
def displacement (H : Submodule ℂ E) (G : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (pr Hᗮ).comp (G.comp (pr H))

theorem displacement_constraints (H : Submodule ℂ E) (G : E →ₗ[ℂ] E) :
    (∀ x, displacement H G x ∈ Hᗮ) ∧
    (∀ x, displacement H G (pr H x) = displacement H G x) := by
  refine ⟨fun x => pr_mem _ _, fun x => ?_⟩
  change pr Hᗮ (G (pr H (pr H x))) = pr Hᗮ (G (pr H x))
  rw [pr_self (pr_mem H x)]

theorem graph_mem_iff (ch : ∀ x, C (pr H x) = C x) (v : E) :
    v ∈ graph H C ↔ ∃ x ∈ H, x + C x = v := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨pr H y, pr_mem _ _, by rw [ch]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, by rw [LinearMap.add_apply, pr_self hx]⟩

theorem graph_pr (hc : ∀ x, C x ∈ Hᗮ) {x : E} (hx : x ∈ H) :
    pr H (x + C x) = x ∧ pr Hᗮ (x + C x) = C x := by
  rw [map_add, pr_self hx, pr_zero.mpr (hc x), add_zero, pr_other, map_add,
    pr_self hx, pr_zero.mpr (hc x), add_zero, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

theorem graph_rank (hc : ∀ x, C x ∈ Hᗮ) (ch : ∀ x, C (pr H x) = C x) :
    finrank ℂ (graph H C) = finrank ℂ H := by
  have h : (graph H C).map (pr H) = H := by
    refine le_antisymm (read_le _ _) (fun x hx => ?_)
    exact ⟨x + C x, (graph_mem_iff ch _).mpr ⟨x, hx, rfl⟩, (graph_pr hc hx).1⟩
  have k : graph H C ⊓ Hᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hv, hz⟩
    obtain ⟨x, hx, rfl⟩ := (graph_mem_iff ch _).mp hv
    have e := pr_zero.mpr hz
    rw [(graph_pr hc hx).1] at e
    simp [e]
  have e := read_rank (graph H C) H
  rwa [h, k, finrank_bot, add_zero, eq_comm] at e

/-- The two directional excess bounds are exactly the operator chord test. -/
theorem chord_iff (hd : 0 ≤ d) :
    (∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖) ↔
    (∀ x ∈ F, ‖pr Hᗮ x‖ ≤ d * ‖x‖) ∧ (∀ x ∈ H, ‖pr Fᗮ x‖ ≤ d * ‖x‖) := by
  constructor
  · intro h
    constructor
    · intro x hx
      simpa only [pr_self hx, pr_other H] using h x
    · intro x hx
      rw [pr_other, norm_sub_rev]
      simpa only [pr_self hx] using h x
  · rintro ⟨h, k⟩ x
    have a := reverse_ceiling hd h _ (pr_mem Hᗮ x)
    have f := k _ (pr_mem H x)
    have e := overlap_energy Hᗮ F x
    rw [overlap_norm, orthogonal_orthogonal] at e
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
    rw [e, mul_pow, pr_sq H x, add_comm (‖pr H x‖^2), mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (pow_le_pow_left₀ (norm_nonneg _) f 2)

/-- A single direction suffices at equal rank and subunit chord. -/
theorem chord_of_directed (hd : 0 ≤ d) (ht : 0 < t) (td : t^2 + d^2 = 1)
    (rank : finrank ℂ H ≤ finrank ℂ F) (h : ∀ x ∈ F, ‖pr Hᗮ x‖ ≤ d * ‖x‖) :
    ∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖ := by
  have a : ∀ x ∈ F, t * ‖x‖ ≤ ‖pr H x‖ := by
    intro x hx
    simpa only [orthogonal_orthogonal] using ceiling_to_floor Hᗮ ht.le td (h x hx)
  have r := reverse_floor ht a rank
  refine (chord_iff hd).mpr ⟨h, ?_⟩
  intro x hx
  apply floor_to_ceiling Fᗮ hd td _ ht.le
  simpa only [orthogonal_orthogonal] using r x hx

/-- Exact threshold in both directions. For b ≥ 0 take
t = 1 / sqrt (1+b²), d = b t. The proof uses no small-slope cutoff. -/
theorem graph_chord_iff (hc : ∀ x, C x ∈ Hᗮ) (ch : ∀ x, C (pr H x) = C x)
    (hb : 0 ≤ b) (ht : 0 < t) (td : t^2 + (b*t)^2 = 1) :
    (∀ x : E, ‖pr (graph H C) x - pr H x‖ ≤ b*t * ‖x‖) ↔
    (∀ x ∈ H, ‖C x‖ ≤ b * ‖x‖) := by
  have hd := mul_nonneg hb ht.le
  have step (x : E) (hx : x ∈ H) :
      ‖pr Hᗮ (x + C x)‖ ≤ b*t * ‖x + C x‖ ↔ ‖C x‖ ≤ b * ‖x‖ := by
    rw [(graph_pr hc hx).2, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _)),
      mul_pow, orthogonal_sum_sq H hx (hc x),
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)), mul_pow b ‖x‖, mul_pow b t]
    rw [mul_pow] at td
    have h := congrArg (fun r : ℝ => r * ‖C x‖^2) td
    constructor
    · intro e
      apply le_of_mul_le_mul_left _ (pow_pos ht 2)
      ring_nf at h e ⊢
      linarith only [h, e]
    · intro e
      have k := mul_le_mul_of_nonneg_left e (sq_nonneg t)
      ring_nf at h k ⊢
      linarith only [h, k]
  constructor
  · intro h x hx
    exact (step x hx).mp (((chord_iff hd).mp h).1 _
      ((graph_mem_iff ch _).mpr ⟨x, hx, rfl⟩))
  · intro h
    apply chord_of_directed hd ht td (graph_rank hc ch).ge
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (graph_mem_iff ch _).mp hv
    exact (step x hx).mpr (h x hx)

theorem graph_cosine (b : ℝ) :
    0 < 1 / Real.sqrt (1 + b^2) ∧
    (1 / Real.sqrt (1 + b^2))^2 + (b * (1 / Real.sqrt (1 + b^2)))^2 = 1 := by
  have h : 0 < 1 + b^2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt h.le]
  field_simp

/-- Sharp spherical transfer on an arbitrary set of tested vectors.
Split at H before applying F-complement. This also covers c = 1. -/
theorem angle_transfer (hc : 0 ≤ c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (td : t^2 + d^2 = 1)
    (dif : ∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖)
    {w : E} (hw : c * ‖w‖ ≤ ‖pr Hᗮ w‖) :
    (c*t - s*d) * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
  obtain ⟨a, b⟩ := (chord_iff hd).mp dif
  have u := ceiling_to_floor F ht td (reverse_ceiling hd a _ (pr_mem Hᗮ w))
  have v := b _ (pr_mem H w)
  have r := floor_to_ceiling H hs cs hw hc
  have y := norm_sub_le (pr Fᗮ w) (pr Fᗮ (pr H w))
  rw [← map_sub, ← pr_other H] at y
  linarith only [u, v, y, mul_le_mul_of_nonneg_left r hd, mul_le_mul_of_nonneg_left hw ht]

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.graph
#print axioms XuGap.Sprint26.displacement
#print axioms XuGap.Sprint26.displacement_constraints
#print axioms XuGap.Sprint26.graph_mem_iff
#print axioms XuGap.Sprint26.graph_pr
#print axioms XuGap.Sprint26.graph_rank
#print axioms XuGap.Sprint26.chord_iff
#print axioms XuGap.Sprint26.chord_of_directed
#print axioms XuGap.Sprint26.graph_chord_iff
#print axioms XuGap.Sprint26.graph_cosine
#print axioms XuGap.Sprint26.angle_transfer
