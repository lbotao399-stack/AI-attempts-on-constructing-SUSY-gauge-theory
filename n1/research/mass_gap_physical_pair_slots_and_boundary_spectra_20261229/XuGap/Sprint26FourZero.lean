import XuGap.Sprint26Transition
import Mathlib.Tactic.Abel

/-!
# Stationary four/zero theorem at the whole graph threshold

The old minus gap is tested on all of minus spin. No lower bound on the
new gap enters the denominator of the projected Gram estimate.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {P H F : Submodule ℂ E} {b c s t d : ℝ}

/-- Literal reflection expression defining NativeGWIndex947.nativeHalf. -/
theorem reflection_overlap (P F : Submodule ℂ E) :
    (1/2:ℂ) • (LinearMap.id + P.reflection.toLinearMap.comp F.reflection.toLinearMap) =
      overlap P F := by
  apply LinearMap.ext
  intro x
  change (1/2:ℂ) • (x + P.reflection (F.reflection x)) = _
  rw [overlap_apply, pr_other P, pr_other F, map_sub, reflection_apply, reflection_apply]
  change (1/2:ℂ) • (x + (2 • pr P (2 • pr F x - x) - (2 • pr F x - x))) = _
  rw [map_sub, map_nsmul]
  apply smul_right_injective E (by norm_num : (2:ℂ) ≠ 0)
  dsimp only
  rw [smul_smul, show (2:ℂ) * (1/2) = 1 by norm_num, one_smul]
  simp only [two_smul]
  abel

theorem angle_positive_iff (hc : 0 < c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hd : 0 ≤ d) (ht : 0 < t) (td : t^2 + d^2 = 1) :
    0 < c*t - s*d ↔ d < c := by
  rw [sub_pos, ← sq_lt_sq₀ (mul_nonneg hs hd) (mul_nonneg hc.le ht.le),
    ← sq_lt_sq₀ hd hc.le, mul_pow, mul_pow]
  have e := congrArg (fun r : ℝ => r * d^2) cs
  have f := congrArg (fun r : ℝ => c^2 * r) td
  ring_nf at e f
  constructor <;> intro h <;> linarith only [e, f, h]

theorem four_zero_count (hc : 0 < c)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Hᗮ w‖)
    (rank : finrank ℂ H + 4 = finrank ℂ P) :
    LinearMap.ker (overlap P H) = Hᗮ ⊓ P ∧ finrank ℂ (LinearMap.ker (overlap P H)) = 4 := by
  have e := signed_index P H
  have k := overlap_kernel P H
  rw [full_minus hc hm, finrank_bot] at e
  rw [full_minus hc hm, sup_bot_eq] at k
  exact ⟨k, by rw [k]; omega⟩

/-- The old-gap direction is essential. A new kernel column is small for
the old overlap. Reversing the projection inside the equal-dimensional
kernels then estimates the old frame projected onto the new kernel. -/
theorem four_zero_transport (hc : 0 < c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hd : 0 ≤ d) (ht : 0 < t) (td : t^2 + d^2 = 1) (lt : d < c)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Hᗮ w‖)
    (rank : finrank ℂ H + 4 = finrank ℂ P) (same : finrank ℂ F = finrank ℂ H)
    (dif : ∀ x : E, ‖pr F x - pr H x‖ ≤ d * ‖x‖) :
    F ⊓ Pᗮ = ⊥ ∧ LinearMap.ker (overlap P F) = Fᗮ ⊓ P ∧
    finrank ℂ ↥(Fᗮ ⊓ P) = 4 ∧
    (∀ x ∈ (Fᗮ ⊓ P)ᗮ, (c*t - s*d) * ‖x‖ ≤ ‖overlap P F x‖) ∧
    (Hᗮ ⊓ P).map (pr (Fᗮ ⊓ P)) = Fᗮ ⊓ P ∧
    (∀ x ∈ Hᗮ ⊓ P, (1 - (d/c)^2) * ‖x‖^2 ≤ ‖pr (Fᗮ ⊓ P) x‖^2 ∧
      ‖pr (Fᗮ ⊓ P) x‖^2 ≤ ‖x‖^2) := by
  have pos := (angle_positive_iff hc hs cs hd ht td).mpr lt
  have top : c ≤ 1 := by nlinarith [sq_nonneg s]
  have top' : t ≤ 1 := by nlinarith [sq_nonneg d]
  have cap : c*t - s*d ≤ 1 := by
    linarith only [mul_le_mul top top' ht.le zero_le_one, mul_nonneg hs hd]
  have new : ∀ w ∈ Pᗮ, (c*t - s*d) * ‖w‖ ≤ ‖pr Fᗮ w‖ :=
    fun w hw => angle_transfer hc.le hs cs hd ht.le td dif (hm w hw)
  obtain ⟨k, m⟩ := four_zero_count hc hm rank
  obtain ⟨l, n⟩ := four_zero_count pos new (by rw [same]; exact rank)
  have old := (overlap_full_gap hc top hm).2
  rw [← k] at old
  have r : ∀ x ∈ LinearMap.ker (overlap P F), ‖overlap P H x‖ ≤ d * ‖x‖ := by
    rw [l]
    rintro x ⟨hx, hp⟩
    have e := dif x
    rw [pr_zero.mpr hx, zero_sub, norm_neg] at e
    rwa [overlap_plus hp]
  have gr := full_kernel_gram hd lt old r (by omega)
  rw [k, l] at gr
  rw [l] at n
  exact ⟨full_minus pos new, l, n, (overlap_full_gap pos cap new).2, gr⟩

/-- The actual stationary expression (1-H)G H. The graph and its rank,
chord, gap, exact count and the projected Gram use the same G and H. -/
theorem stationary_four_zero (P H : Submodule ℂ E) (G : E →ₗ[ℂ] E)
    (hc : 0 < c) (hs : 0 ≤ s) (cs : c^2 + s^2 = 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Hᗮ w‖)
    (rank : finrank ℂ H + 4 = finrank ℂ P)
    (hb : 0 ≤ b) (small : s*b < c)
    (bound : ∀ x ∈ H, ‖displacement H G x‖ ≤ b * ‖x‖) :
    let F := graph H (displacement H G)
    let t := 1 / Real.sqrt (1 + b^2)
    F ⊓ Pᗮ = ⊥ ∧ LinearMap.ker (overlap P F) = Fᗮ ⊓ P ∧
    finrank ℂ ↥(Fᗮ ⊓ P) = 4 ∧
    (∀ x ∈ (Fᗮ ⊓ P)ᗮ, (c*t - s*(b*t)) * ‖x‖ ≤ ‖overlap P F x‖) ∧
    (Hᗮ ⊓ P).map (pr (Fᗮ ⊓ P)) = Fᗮ ⊓ P ∧
    (∀ x ∈ Hᗮ ⊓ P, (1 - (b*t/c)^2) * ‖x‖^2 ≤ ‖pr (Fᗮ ⊓ P) x‖^2 ∧
      ‖pr (Fᗮ ⊓ P) x‖^2 ≤ ‖x‖^2) := by
  obtain ⟨ht, td⟩ := graph_cosine b
  obtain ⟨a, e⟩ := displacement_constraints H G
  have hd := mul_nonneg hb ht.le
  have lt := (angle_positive_iff hc hs cs hd ht td).mp
    (by rw [← mul_assoc, ← sub_mul]; exact mul_pos (sub_pos.mpr small) ht)
  exact four_zero_transport hc hs cs hd ht td lt hm rank (graph_rank a e)
    ((graph_chord_iff a e hb ht td).mpr bound)

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.reflection_overlap
#print axioms XuGap.Sprint26.angle_positive_iff
#print axioms XuGap.Sprint26.four_zero_count
#print axioms XuGap.Sprint26.four_zero_transport
#print axioms XuGap.Sprint26.stationary_four_zero
