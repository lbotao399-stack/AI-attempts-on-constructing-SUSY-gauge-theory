import ChargeLimit.ForceEnvelope

/-! A single global shift restores the energy convention exp(-β A).
The two nonnegative densities keep all original plaquette exponentials. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

def shift (N : ℕ+) (z : ℂ) := Complex.exp (-z * (faces N).card)

def weight (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :=
  Real.exp (-β * action U) * ∏ q ∈ faces N, c (loop q U)

def upper (e : Edge (N*2)) (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :=
  Real.exp (-β * action U) *
    ∑ p ∈ incident e, ∏ q ∈ (faces N).erase p, c (loop q U)

def marked (r : Bool) (e : Edge (N*2)) (a : Fin 3) (z : ℂ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) := shift N z * force r e a z c U

lemma shift_value (z : ℂ) (U : GaugeField (N*2)) :
    ‖shift N z‖ * boltzmann z U = Real.exp (-z.re * action U) := by
  rw [shift,Complex.norm_exp,boltzmann,← Real.exp_add,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,mul_zero,sub_zero,Complex.neg_re]
  congr 1
  ring

theorem shift_weight (hc : IsCutoff c) (z : ℂ) (U : GaugeField (N*2)) :
    ‖shift N z‖ * ‖density z c U‖ = weight z.re c U := by
  rw [density_norm hc,← mul_assoc,shift_value,weight]

theorem shift_upper (hc : IsCutoff c) (e : Edge (N*2)) (z : ℂ) (U : GaugeField (N*2)) :
    ‖shift N z‖ * envelope e z c U = upper e z.re c U := by
  rw [envelope_eq hc,← mul_assoc,shift_value,upper]

theorem shifted (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) :
    ‖marked r e a z c U‖^2 ≤ weight z.re c U * (costSq K z * upper e z.re c U) := by
  rw [marked,norm_mul,mul_pow,← shift_weight K.valid,← shift_upper K.valid]
  refine (mul_le_mul_of_nonneg_left (full K r e a z U) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end ChargeLimit.Force
