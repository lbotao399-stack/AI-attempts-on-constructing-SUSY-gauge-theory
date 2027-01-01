import ChargeLimit.IntegratedMarks

/-! Cancel the logarithmic derivative without excluding a zero on any face. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Equation (spot)
open Adapter (legacy)
open Tree (pulse)
variable {g : Fields N → ℝ} (r : Bool) (e : Edge N) (a : Fin 3)

variable (K : Force.Collar c)

lemma mark_weight (β : ℝ) (U : GaugeField (N*2)) :
    wilsonWeight β c U = Real.exp (β * ((Force.faces N).card - energy (point U))) *
      cutoff K (point U) := by
  rw [cutoff_value,Laplace.weight_eq β K.valid,Laplace.weight_eq 0 K.valid,energy_value,
    zero_mul,Real.exp_zero,one_mul]

theorem undivided_slope (β : ℝ) (U : GaugeField (N*2)) :
    cutoff K (point U) * Adapter.logSlope r (wilsonFamily N β K.valid) e a U =
      strike r e a (cutoff K) (point U) - β * (cutoff K (point U) * strike r e a energy (point U)) := by
  let V := fun t => legacy r e a t U
  have hd := strike_deriv r e a (cutoff_smooth K N) U
  by_cases h : cutoff K (point U) = 0
  · have he : IsLocalMin (fun t => cutoff K (point (V t))) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [show V 0 = U from Tree.no_turn _ _ _ _,h,cutoff_value]
      exact (wilsonFamily N 0 K.valid).nonneg _
    rw [he.hasDerivAt_eq_zero hd,h,zero_mul,zero_mul,mul_zero,sub_zero]
  have ha := strike_deriv r e a (energy_smooth N) U
  have hw := (((ha.const_sub (↑(Force.faces N).card : ℝ)).const_mul β).exp).mul hd
  have hp : (fun t => Real.exp (β * ((Force.faces N).card - energy (point (V t)))) *
      cutoff K (point (V t))) 0 ≠ 0 := by
    dsimp only
    rw [show V 0 = U from Tree.no_turn _ _ _ _]
    exact mul_ne_zero (Real.exp_pos _).ne' h
  have hl := (hw.log hp).deriv
  simp only [Pi.mul_apply,Tree.no_turn] at hl
  change _ * _root_.deriv (fun t => Real.log (wilsonWeight β c (legacy r e a t U))) 0 = _
  simp only [mark_weight K,hl]
  field_simp
  ring

theorem split_link (hb : β ≠ 0) (U : GaugeField (N*2)) :
    cutoff K (point U) * Tree.responseLink K β r e a U =
      bulkMark r e a K (point U) + β⁻¹ * edgeMark r e a K (point U) := by
  rw [Tree.responseLink,mul_left_comm,undivided_slope,bulkMark,edgeMark]
  field_simp
  ring

end Model

end ChargeLimit.Thermal
