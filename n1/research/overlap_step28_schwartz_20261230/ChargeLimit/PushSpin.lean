import ChargeLimit.PushJoint
import ChargeLimit.EquationShift

/-! Push the exact clover variation. The shift and the spectator are
conditioned jointly in every term, including when they overlap. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

def basis (cut : Lattice N) (p : Paper.Component N) (V : GaugeField N) : Grassmann N :=
  slopeForm (onSpin chargeConj * overlap cut V) p

lemma push_one (ho : Tame O) {f : GaugeField (N*2) → ℂ} (hf : Tame f)
    (cut : Lattice N) (w : Weight N) (p : Paper.Component N) :
    Carries cut w O (fun U => f U • slopeForm (pairForm cut U) p)
      (fun V => G cut V * W w (fun U => f U • O U) V * basis cut p V) := by
  have t := (tame_form (form_continuous cut)).map (Paper.deriv p)
  have d := (scalar ho hf cut w).append (basis cut p) t (by
    intro U hu
    rw [masked_eq _ (w.regular U hu),deriv_form]
    rfl)
  simpa only [smul_mul_assoc,one_mul,basis,pairForm] using d

def spin (cut : Lattice N) (w : Weight N) (O : Mark N) (β : ℝ)
    (x : Lattice N) (α : Fin 4) : Coarse N :=
  fun V => ∑ s, ∑ a, -(G cut V * W w (fun U => Equation.shift β x α s a U • O U) V *
    basis cut (x,s,a) V)

theorem spin_row (ho : Tame O) (w : Weight N) (β : ℝ) (x : Lattice N) (α : Fin 4) :
    Carries (opposite N) w O (spinRow β x α) (spin (opposite N) w O β x α) :=
  Carries.sum fun s => Carries.sum fun a =>
    (push_one ho (smooth_shift β x α s a).tame (opposite N) w (x,s,a)).neg

end ChargeLimit.Push
