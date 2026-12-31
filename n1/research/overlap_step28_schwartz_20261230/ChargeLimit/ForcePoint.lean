import ChargeLimit.ForceDerivative
import ChargeLimit.ForceSpare

/-! Pointwise bounds on each physical replacement. In the quadratic
estimate one full copy of the original density survives. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ} (K : Collar c)

def price (z : ℂ) (g : SU2) := 2 * ((‖z‖ * chord g)^2 + 12) * K.C

include K

lemma price_nonneg (z : ℂ) (g : SU2) : 0 ≤ price K z g := by
  have := K.pos
  unfold price
  positivity

theorem small_field (hp : p ∈ incident e) (r : Bool) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) :
    ‖replacement r e a z c U p‖ ≤
      ‖spare z c U p‖ * ((‖z‖ + 2) * K.C * chord (loop p U)) := by
  rw [hit,norm_mul]
  have k := weak K (moves hp r a U) z
  rw [path_zero] at k
  exact mul_le_mul_of_nonneg_left k (norm_nonneg _)

theorem square_cost (hp : p ∈ incident e) (r : Bool) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) :
    ‖replacement r e a z c U p‖ ^ 2 ≤
      ‖density z c U‖ * (price K z (loop p U) * ‖spare z c U p‖) := by
  have q := reserve K (moves hp r a U) z
  rw [path_zero] at q
  rw [hit,norm_mul,mul_pow,← restore_norm K.valid (on_face hp)]
  exact (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans (by unfold price; ring_nf; exact le_rfl)

theorem support_chord (hp : p ∈ incident e) (r : Bool) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) (h : replacement r e a z c U p ≠ 0) :
    chord (loop p U) ≤ 1/1000 := by
  apply K.valid.small
  intro h0
  apply h
  apply support K.valid hp r a z z
  rw [← restore (on_face hp),h0,Complex.ofReal_zero,mul_zero]

theorem capped_cost (hp : p ∈ incident e) (r : Bool) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) :
    ‖replacement r e a z c U p‖ ^ 2 ≤
      ‖density z c U‖ * (2*((‖z‖/1000)^2+12)*K.C * ‖spare z c U p‖) := by
  have := K.pos
  by_cases h : replacement r e a z c U p = 0
  · rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity
  have l : ‖z‖ * chord (loop p U) ≤ ‖z‖/1000 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (support_chord K hp r a z U h) (norm_nonneg _)
  refine (square_cost K hp r a z U).trans ?_
  have hg := chord_nonneg (loop p U)
  unfold price
  gcongr

end ChargeLimit.Force
