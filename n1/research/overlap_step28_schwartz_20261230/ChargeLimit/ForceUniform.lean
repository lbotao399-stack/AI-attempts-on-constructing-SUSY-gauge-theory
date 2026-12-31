import ChargeLimit.ForcePoly
import ChargeLimit.ForceHard

/-! Uniform in period, location, number of distinct flags and all marks.
The RHS remains a pair of undivided integrals in the same conditional law. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Push (fill)
open Equation (Mark)
variable {c : SU2 → ℝ} {O : Mark N}

open Haar (Square)
open Filter

theorem fixed_loss (K : Collar c) (k : ℕ) :
    ∀ᶠ γ : ℝ in atTop, ∀ {N : ℕ+} (r : Bool) (l : Edge N) (a : Fin 3)
      {O : Mark N}, Tame O → ∀ (φ : Grassmann N →ₗ[ℂ] ℂ)
        (V : GaugeField N) (B : Finset (Square N)), B.Nonempty → hard B V (threshold γ) →
      γ^k * ‖shift N γ * φ (Push.D r (wilsonFamily N γ K.valid) l a O V)‖^2 ≤
        mass (γ/2) c V * ((156 * K.C * Real.exp (-(1/16) * B.card * scale γ^2)) *
          second (Equation.spot r l) (γ/2) c V O φ) := by
  filter_upwards [eventually_gt_atTop 0,paid_price K k]
    with γ hp h N r l a O ho φ V B hB hh
  have hb : (1:ℝ) ≤ B.card := by exact_mod_cast (Finset.card_pos.mpr hB)
  have d := conditional_hard K r l a γ ho φ V B (show γ/2 ≤ γ by linarith)
    (threshold_pos hp).le hh
  have hm : 0 ≤ mass (γ/2) c V := integral_nonneg fun _ => weight_nonneg K.valid _ _
  have hs : 0 ≤ second (Equation.spot r l) (γ/2) c V O φ := integral_nonneg fun _ =>
    mul_nonneg (upper_nonneg K.valid _ _ _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg hp.le k)).trans ?_
  rw [mul_left_comm (γ^k),← mul_assoc (γ^k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ hb) hs) hm

end ChargeLimit.Force
