import ChargeLimit.ForceReserve
import ChargeLimit.ForceTurn

/-! Continuity and one-face reserves for shifted absolute weights. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

theorem weight_cont (hc : IsCutoff c) (β : ℝ) (N : ℕ+) :
    Continuous (weight (N:=N) β c) := by
  have h : Continuous (fun U : GaugeField (N*2) => density (β:ℂ) c U) :=
    continuous_finsetProd _ fun q _ => atom_cont hc β q
  have he : weight (N:=N) β c = fun U => ‖shift N β‖ * ‖density β c U‖ :=
    funext fun U => (shift_weight hc β U).symm
  rw [he]
  exact continuous_const.mul h.norm

theorem upper_cont (hc : IsCutoff c) (e : Edge (N*2)) (β : ℝ) :
    Continuous (upper e β c) := by
  have he : upper e β c = fun U => ‖shift N β‖ * envelope e β c U :=
    funext fun U => (shift_upper hc e β U).symm
  rw [he]
  exact continuous_const.mul (envelope_cont hc e β)

lemma marked_cont (hc : IsCutoff c) (r : Bool) (e : Edge (N*2)) (a : Fin 3) (z : ℂ) :
    Continuous (marked r e a z c) :=
  continuous_const.mul (force_cont hc r e a z)

theorem hard_cost (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) {β L : ℝ} (hb : β ≤ z.re) (h : L ≤ action U) (f g : ℂ) :
    ‖marked r e a z c U * f * g‖^2 ≤
      weight β c U * ‖f‖^2 *
      ((Real.exp (-2 * (z.re-β) * L) * costSq K z) * (upper e β c U * ‖g‖^2)) := by
  rw [norm_mul,norm_mul,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (reserve_sq K r e a z hb h) (sq_nonneg _)) (sq_nonneg _)).trans ?_
  exact le_of_eq (by unfold budget; ring)

end ChargeLimit.Force
