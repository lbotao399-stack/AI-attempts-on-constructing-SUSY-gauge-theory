import Mathlib

/-! A bounded complex line through the two outputs. The limit on the aspect ratio fixes the loss. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open Metric Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def Line (L t : ℝ) (x y : E) : Prop :=
  ∃ (R H : ℝ) (f : ℂ → E), 0 < R ∧ 2 * H ≤ L * R ∧
    f 0 = x ∧ f (t : ℂ) = y ∧ ‖y‖ ≤ H ∧ DifferentiableOn ℂ f (ball 0 R) ∧
    ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ < H

theorem Line.estimate {L t : ℝ} {x y : E} (h : Line L t x y)
    (hL : 0 ≤ L) (ht : 0 ≤ t) : dist x y ≤ L * t := by
  obtain ⟨R,H,f,hR,hH,rfl,rfl,hy,hd,hf⟩ := h
  have hx := hf 0 (mem_ball_self hR)
  by_cases hs : t < R
  · have hm : MapsTo f (ball 0 R) (ball (f 0) (2*H)) := by
      intro z hz
      apply mem_ball.mpr
      apply (dist_le_norm_add_norm _ _).trans_lt
      linarith [hf z hz]
    have ht' : dist (t : ℂ) 0 = t := by
      rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    have hv := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
      (mem_ball.mpr (ht'.trans_lt hs))
    rw [ht',dist_comm] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hR).mpr hH) ht)
  · apply (dist_le_norm_add_norm _ _).trans
    linarith [mul_le_mul_of_nonneg_left (not_lt.mp hs) hL]

theorem Line.bound {L t : ℝ} {x y : E} (h : Line L t x y)
    (hL : 0 ≤ L) (ht : 0 ≤ t) {u : ℝ} (hu : t ≤ u) : dist x y ≤ L * u :=
  (h.estimate hL ht).trans (mul_le_mul_of_nonneg_left hu hL)

#print axioms TwistedVacuum.Line
#print axioms TwistedVacuum.Line.estimate
#print axioms TwistedVacuum.Line.bound

end TwistedVacuum
end
